// Copyright 2026 ETH Zurich and University of Bologna.
// Solderpad Hardware License, Version 0.51, see LICENSE for details.
// SPDX-License-Identifier: SHL-0.51

`include "auteur/timing.svh"

module auteur_dotp
  import auteur_pkg::*;
#(
  parameter int unsigned    NrIn = 1,
  parameter int unsigned    NrJoinStages = 1,
  localparam int unsigned   NrJoinsPerStageWidth = NrJoinStages != 0 ? NrJoinStages : 1,
  parameter int unsigned    NrJoinsPerStage [NrJoinsPerStageWidth-1:0] = '{default: 2},
  parameter int unsigned    BlockSize = NrIn,
  parameter int unsigned    InSuperFmtManBits = 1,
  parameter int unsigned    InSuperFmtExpBits = 1,
  parameter int unsigned    OutSuperFmtManBits = 1,
  parameter int unsigned    OutSuperFmtExpBits = 1,
  parameter int unsigned    ScaleSuperFmtManBits = 1,
  parameter int unsigned    ScaleSuperFmtExpBits = 1,
  // Indicates that the input mantissae include the explicit leading 1 (i.e., they are unnormalized).
  // This is useful when combining two narrow formats whose combined explicit mantissa bits are insufficient to fill the mantissa of a wider target format.
  // As an example, expanding two E2M1 inputs into one E4M3 format requires these explicit leading 1s to fill the target mantissa.
  parameter bit             InManUnnorm = 0,
  parameter int unsigned    AccExtraBits = 1,
  parameter int unsigned    YDelay = 0,
  parameter int unsigned    ScalesDelay = 0,
  parameter dotp_pipe_cfg_t PipeCfg = '{default: '0},
  // Specifies whether FIFOs should be used to synchronize the various branches.
  // Only use this option if the number of pipeline stages is very high and the paths are significantly unbalanced.
  parameter bit             SyncWithFifos = 0,

  localparam int unsigned   NrBlocks = NrIn/BlockSize,

  localparam type in_super_fmt_t = struct packed {
    logic                                     sign;
    logic [InSuperFmtExpBits-1:0]             exponent;
    logic [InSuperFmtManBits+InManUnnorm-1:0] mantissa;
  },
  localparam type out_super_fmt_t = struct packed {
    logic                          sign;
    logic [OutSuperFmtExpBits-1:0] exponent;
    logic [OutSuperFmtManBits-1:0] mantissa;
  },
  localparam type scale_super_fmt_t = struct packed {
    logic                            sign;
    logic [ScaleSuperFmtExpBits-1:0] exponent;
    logic [ScaleSuperFmtManBits-1:0] mantissa;
  },
  localparam type dotp_cfg_t = struct packed {
    logic [cf_math_pkg::idx_width(NrJoinStages+1)-1:0] num_joins;
  }
) (
  input  logic                            clk_i,
  input  logic                            rst_ni,

  input  dotp_cfg_t                       cfg_i,

  input  logic                            in_valid_i,
  input  in_super_fmt_t [NrIn-1:0]        x_i,
  input  in_super_fmt_t [NrIn-1:0]        w_i,
  input  fp_flags_t [NrIn-1:0]            x_flags_i,
  input  fp_flags_t [NrIn-1:0]            w_flags_i,

  input  logic                            y_valid_i,
  input  out_super_fmt_t                  y_i,
  input  fp_flags_t                       y_flags_i,

  input  logic                            scale_valid_i,
  input  scale_super_fmt_t [NrBlocks-1:0] x_scale_i,
  input  scale_super_fmt_t [NrBlocks-1:0] w_scale_i,
  input  fp_flags_t [NrBlocks-1:0]        x_scale_flags_i,
  input  fp_flags_t [NrBlocks-1:0]        w_scale_flags_i,

  output logic                            out_valid_o,
  output out_super_fmt_t                  z_o,
  output fp_flags_t                       z_flags_o
);
  function automatic int unsigned get_max_stage_width();
    int unsigned res = 0;

    for (int unsigned s = 0; s < NrJoinsPerStageWidth; s++) begin
      res = res < NrJoinsPerStage[s] ? NrJoinsPerStage[s] : res;
    end

    return res;
  endfunction

  localparam int unsigned MantAccFracWidth = OutSuperFmtManBits + AccExtraBits;
  localparam int unsigned MantAccIntWidth  = $clog2(NrIn) + 2 + 1; // Maximum possible number of carry bits + largest mantissa overflow + implicit 1
  localparam int unsigned MantAccWidth     = 1 + MantAccIntWidth + MantAccFracWidth; // We add the sign bit
  localparam int unsigned ShiftAmountWidth = $clog2(2+1+MantAccFracWidth);
  localparam int unsigned MaxInWidth       = get_max_width(NrJoinsPerStage, NrJoinStages);
  localparam int unsigned NrInMaxWidth     = NrIn / MaxInWidth;
  localparam int unsigned MaxStageWidth    = get_max_stage_width();

  localparam int unsigned OutSuperFmtBias = (1<<(OutSuperFmtExpBits-1)) - 1;


  logic [NrIn-1:0]                                    x_sign_d, x_sign_q,
                                                      w_sign_d, w_sign_q;

  logic [NrIn-1:0][InSuperFmtExpBits-1:0]             x_exp_d, x_exp_q,
                                                      w_exp_d, w_exp_q;

  logic [NrIn-1:0][InSuperFmtManBits+InManUnnorm-1:0] x_mant_d, x_mant_q,
                                                      w_mant_d, w_mant_q;

  fp_flags_t [NrIn-1:0]                               x_flags_d, x_flags_q,
                                                      w_flags_d, w_flags_q;

  dotp_cfg_t                                          cfg_mant_inputs_d, cfg_mant_inputs_q;
  dotp_cfg_t                                          cfg_exp_inputs_d, cfg_exp_inputs_q;

  logic in_valid_mant_d, in_valid_mant_q,
        in_valid_exp_d, in_valid_exp_q;

  for (genvar i = 0; i < NrIn; i++) begin : assign_pipe_inputs
    assign x_sign_d[i] = x_i[i].sign;
    assign x_exp_d[i]  = x_i[i].exponent;
    assign x_mant_d[i] = x_i[i].mantissa;

    assign w_sign_d[i] = w_i[i].sign;
    assign w_exp_d[i]  = w_i[i].exponent;
    assign w_mant_d[i] = w_i[i].mantissa;
  end

  assign x_flags_d = x_flags_i;
  assign w_flags_d = w_flags_i;

  assign in_valid_mant_d = in_valid_i;
  assign in_valid_exp_d  = in_valid_i;

  assign cfg_mant_inputs_d = cfg_i;
  assign cfg_exp_inputs_d  = cfg_i;

  `AUTEUR_PIPE(cfg_mant_inputs_pipe,  PipeCfg.input_path.mantissa_path.inputs, dotp_cfg_t                                        , cfg_mant_inputs_d, cfg_mant_inputs_q, in_valid_mant_d)
  `AUTEUR_PIPE(cfg_exp_inputs_pipe ,  PipeCfg.input_path.exponent_path.inputs, dotp_cfg_t                                        , cfg_exp_inputs_d , cfg_exp_inputs_q , in_valid_exp_d )

  `AUTEUR_PIPE(x_sign_pipe         , PipeCfg.input_path.mantissa_path.inputs, logic [NrIn-1:0]                                   , x_sign_d         , x_sign_q         , in_valid_mant_d)
  `AUTEUR_PIPE(x_exp_pipe          , PipeCfg.input_path.exponent_path.inputs, logic [NrIn-1:0][InSuperFmtExpBits-1:0]            , x_exp_d          , x_exp_q          , in_valid_exp_d )
  `AUTEUR_PIPE(x_mant_pipe         , PipeCfg.input_path.mantissa_path.inputs, logic [NrIn-1:0][InSuperFmtManBits+InManUnnorm-1:0], x_mant_d         , x_mant_q         , in_valid_mant_d)
  `AUTEUR_PIPE(x_flags_pipe        , PipeCfg.input_path.mantissa_path.inputs, fp_flags_t [NrIn-1:0]                              , x_flags_d        , x_flags_q        , in_valid_mant_d)


  `AUTEUR_PIPE(w_sign_pipe         , PipeCfg.input_path.mantissa_path.inputs, logic [NrIn-1:0]                                   , w_sign_d         , w_sign_q         , in_valid_mant_d)
  `AUTEUR_PIPE(w_exp_pipe          , PipeCfg.input_path.exponent_path.inputs, logic [NrIn-1:0][InSuperFmtExpBits-1:0]            , w_exp_d          , w_exp_q          , in_valid_exp_d )
  `AUTEUR_PIPE(w_mant_pipe         , PipeCfg.input_path.mantissa_path.inputs, logic [NrIn-1:0][InSuperFmtManBits+InManUnnorm-1:0], w_mant_d         , w_mant_q         , in_valid_mant_d)
  `AUTEUR_PIPE(w_flags_pipe        , PipeCfg.input_path.mantissa_path.inputs, fp_flags_t [NrIn-1:0]                              , w_flags_d        , w_flags_q        , in_valid_mant_d)

  `AUTEUR_PIPE_VALID(in_valid_mant_pipe, PipeCfg.input_path.mantissa_path.inputs, in_valid_mant_d, in_valid_mant_q)
  `AUTEUR_PIPE_VALID(in_valid_exp_pipe , PipeCfg.input_path.exponent_path.inputs, in_valid_exp_d , in_valid_exp_q )


  logic [NrBlocks-1:0]  in_is_infinity_d, in_is_infinity_q,
                        in_is_nan_d, in_is_nan_q;

  logic [NrBlocks-1:0]  in_prod_any_positive_infinity_d, in_prod_any_negative_infinity_d, in_prod_any_positive_infinity_q, in_prod_any_negative_infinity_q,
                        in_prod_any_zero_d, in_prod_any_zero_q;

  always_comb begin : detect_input_exceptions
    in_is_infinity_d                = '0;
    in_is_nan_d                     = '0;
    in_prod_any_positive_infinity_d = '0;
    in_prod_any_negative_infinity_d = '0;
    in_prod_any_zero_d              = '0;

    if (cfg_mant_inputs_q.num_joins <= NrJoinStages) begin
      for (int unsigned b = 0; b < NrBlocks; b++) begin
        for (int unsigned e = 0; e < BlockSize; e++) begin
          in_is_infinity_d[b] |= x_flags_q[b*BlockSize+e].is_infinity | w_flags_q[b*BlockSize+e].is_infinity;
          in_is_nan_d[b]      |= x_flags_q[b*BlockSize+e].is_nan | w_flags_q[b*BlockSize+e].is_nan | (x_flags_q[b*BlockSize+e].is_infinity & w_flags_q[b*BlockSize+e].is_zero) | (w_flags_q[b*BlockSize+e].is_infinity & x_flags_q[b*BlockSize+e].is_zero);

          in_prod_any_positive_infinity_d[b] |= (x_flags_q[b*BlockSize+e].is_infinity | w_flags_q[b*BlockSize+e].is_infinity) & (x_sign_q[b*BlockSize+e] == w_sign_q[b*BlockSize+e]);
          in_prod_any_negative_infinity_d[b] |= (x_flags_q[b*BlockSize+e].is_infinity | w_flags_q[b*BlockSize+e].is_infinity) & (x_sign_q[b*BlockSize+e] ^ w_sign_q[b*BlockSize+e]);
          in_prod_any_zero_d[b]              |= (x_flags_q[b*BlockSize+e].is_zero | w_flags_q[b*BlockSize+e].is_zero);
        end

        in_is_nan_d[b] |= in_prod_any_positive_infinity_d[b] && in_prod_any_negative_infinity_d[b];
      end
    end
  end

  `AUTEUR_PIPE(in_is_infinity_pipe               , get_input_flags_delay(PipeCfg), logic [NrBlocks-1:0], in_is_infinity_d               , in_is_infinity_q               , in_valid_mant_q)
  `AUTEUR_PIPE(in_is_nan_pipe                    , get_input_flags_delay(PipeCfg), logic [NrBlocks-1:0], in_is_nan_d                    , in_is_nan_q                    , in_valid_mant_q)
  `AUTEUR_PIPE(in_prod_any_positive_infinity_pipe, get_input_flags_delay(PipeCfg), logic [NrBlocks-1:0], in_prod_any_positive_infinity_d, in_prod_any_positive_infinity_q, in_valid_mant_q)
  `AUTEUR_PIPE(in_prod_any_negative_infinity_pipe, get_input_flags_delay(PipeCfg), logic [NrBlocks-1:0], in_prod_any_negative_infinity_d, in_prod_any_negative_infinity_q, in_valid_mant_q)
  `AUTEUR_PIPE(in_prod_any_zero_pipe             , get_input_flags_delay(PipeCfg), logic [NrBlocks-1:0], in_prod_any_zero_d             , in_prod_any_zero_q             , in_valid_mant_q)

  typedef int unsigned leading_bit_positions_t [NrJoinStages:0];

  function automatic leading_bit_positions_t gen_leading_bit_positions();
    int unsigned res [NrJoinStages:0];

    for (int unsigned s = 0; s <= NrJoinStages; s++)
      res[s] = get_max_width(NrJoinsPerStage, s);

    return res;
  endfunction

  localparam int unsigned LeadingBitPositions [NrJoinStages:0] = gen_leading_bit_positions();

  typedef int unsigned leading_bit_positions_table_t [NrJoinStages:0][MaxInWidth-1:0];

  function automatic leading_bit_positions_table_t gen_leading_bit_positions_table();
    int unsigned res [NrJoinStages:0][MaxInWidth-1:0];

    for (int unsigned s = 0; s <= NrJoinStages; s++) begin
      for (int unsigned i = 0; i < MaxInWidth; i++) begin
        res[s][i] = (i / LeadingBitPositions[s] + 1) * LeadingBitPositions[s];
      end
    end

    return res;
  endfunction

  localparam int unsigned LeadingBitPositionsTable [NrJoinStages:0][MaxInWidth-1:0] = gen_leading_bit_positions_table();

  logic [NrJoinStages:0][NrIn-1:0][2*InSuperFmtManBits-1:0] prod_mant_no_carry;
  logic [NrJoinStages:0][NrIn-1:0][1:0]                     prod_mant_carry;

  logic [NrJoinStages:0][NrIn-1:0][InSuperFmtExpBits-1:0] prod_exp_no_carry;
  logic [NrJoinStages:0][NrIn-1:0]                        prod_exp_carry;

  logic [NrJoinStages:0][NrIn-1:0] prod_sign;

  for (genvar i = 0; i < NrIn; i++) begin : gen_initial_products
    logic x_lead, w_lead;

    // If the input mantissa is normalized, we statically set the leading bit
    if (InManUnnorm == 0) begin
      assign x_lead = (i%MaxInWidth)+1 == LeadingBitPositionsTable[cfg_mant_inputs_q.num_joins][i%MaxInWidth] ? ~x_flags_q[i].is_denormal : 1'b0;
      assign w_lead = (i%MaxInWidth)+1 == LeadingBitPositionsTable[cfg_mant_inputs_q.num_joins][i%MaxInWidth] ? ~w_flags_q[i].is_denormal : 1'b0;
    end else begin
      assign x_lead = x_mant_q[i][InSuperFmtManBits];
      assign w_lead = w_mant_q[i][InSuperFmtManBits];
    end

    assign {prod_mant_carry[0][i],prod_mant_no_carry[0][i]} = {x_lead,x_mant_q[i][InSuperFmtManBits-1:0]}*{w_lead,w_mant_q[i][InSuperFmtManBits-1:0]};
    assign {prod_exp_carry[0][i],prod_exp_no_carry[0][i]} = x_exp_q[i] + w_exp_q[i];
    assign prod_sign[0][i] = x_sign_q[i] ^ w_sign_q[i];
  end

  typedef int unsigned mant_shifts_t [MaxStageWidth*(MaxStageWidth-1)-1:0];

  // Generate the required shifts to align expanded products
  function automatic mant_shifts_t gen_shifts(input int unsigned stage_width);
    mant_shifts_t res = '{default: '0};

    for (int unsigned i = 0; i < stage_width; i++) begin
      for (int unsigned j = 0; j < stage_width-1; j++) begin
        res[i*(stage_width-1)+j] = i + j + (j >= i);
      end
    end

    return res;
  endfunction

  for (genvar s = 0; s < NrJoinStages; s++) begin : gen_join_stages
    localparam int unsigned JoinWidth  = get_max_width(NrJoinsPerStage, s);
    localparam int unsigned StageWidth = NrJoinsPerStage[s];

    localparam int unsigned ProdMantShifts [MaxStageWidth*(MaxStageWidth-1)-1:0] = gen_shifts(StageWidth);

    for (genvar c = 0; c < NrIn/JoinWidth; c+=StageWidth) begin : gen_per_element_join
      localparam int unsigned InCatWidth  = InManUnnorm == 0 ? InSuperFmtManBits*JoinWidth + 1 : (InSuperFmtManBits+InManUnnorm)*JoinWidth;
      localparam int unsigned InProdWidth = InManUnnorm == 0 ? 2*InCatWidth - 1 : 2*InCatWidth;

      logic [StageWidth-1:0][InCatWidth-1:0]  x_cat, w_cat;

      logic [StageWidth*(StageWidth-1)-1:0][InProdWidth-1:0] prod_mant;

      logic                   mant_carry;
      logic                   exp_carry;

      if (InManUnnorm == 0) begin
        for (genvar e = 0; e < StageWidth; e++) begin
          for (genvar i = 0; i < JoinWidth; i++) begin
            assign x_cat[e][i*InSuperFmtManBits+:InSuperFmtManBits] = x_mant_q[(c+e)*JoinWidth+i];
            assign w_cat[e][i*InSuperFmtManBits+:InSuperFmtManBits] = w_mant_q[(c+e)*JoinWidth+i];
          end

          if (e != StageWidth-1) begin
            assign x_cat[e][InSuperFmtManBits*JoinWidth] = 1'b0;
            assign w_cat[e][InSuperFmtManBits*JoinWidth] = 1'b0;
          end else begin
            assign x_cat[e][InSuperFmtManBits*JoinWidth] = (((c+StageWidth)*JoinWidth-1)%MaxInWidth)+1 == LeadingBitPositionsTable[cfg_mant_inputs_q.num_joins][((c+StageWidth)*JoinWidth-1)%MaxInWidth] ? ~x_flags_q[(c+e+1)*JoinWidth-1].is_denormal : 1'b0;
            assign w_cat[e][InSuperFmtManBits*JoinWidth] = (((c+StageWidth)*JoinWidth-1)%MaxInWidth)+1 == LeadingBitPositionsTable[cfg_mant_inputs_q.num_joins][((c+StageWidth)*JoinWidth-1)%MaxInWidth] ? ~w_flags_q[(c+e+1)*JoinWidth-1].is_denormal : 1'b0;
          end
        end
      end else begin
        for (genvar e = 0; e < StageWidth; e++) begin : concat_mantissae
          assign x_cat[e] = x_mant_q[(c+e+1)*JoinWidth-1:(c+e)*JoinWidth];
          assign w_cat[e] = w_mant_q[(c+e+1)*JoinWidth-1:(c+e)*JoinWidth];
        end
      end

      for (genvar i = c*JoinWidth; i < (c+StageWidth)*JoinWidth-1; i++) begin : assign_unchanged_carries
        if (InManUnnorm == 0) begin
          assign prod_mant_carry[s+1][i] = prod_mant_carry[s][i];
        end

        assign prod_exp_carry[s+1][i] = (i+1) % (JoinWidth) == 0 ? (cfg_exp_inputs_q.num_joins <= s ? prod_exp_carry[s][i] : 1'b0) : prod_exp_carry[s][i];
      end

      for (genvar i = 0; i < StageWidth; i++) begin
        for (genvar j = 0; j < StageWidth-1; j++) begin
          assign prod_mant[i*(StageWidth-1)+j] = cfg_mant_inputs_q.num_joins > s ? x_cat[i] * w_cat[j + (j >= i)] : '0;
        end
      end

      if (InManUnnorm == 0) begin : gen_norm_products

        always_comb begin
          {mant_carry,prod_mant_no_carry[s+1][(c+StageWidth)*JoinWidth-1:c*JoinWidth]} = prod_mant_no_carry[s][(c+StageWidth)*JoinWidth-1:c*JoinWidth];

          for (int unsigned i = 0; i < StageWidth*(StageWidth-1); i++) begin
            // Here we have InCatWidth-1 since we subtract the implicit 1 contribution from the total width
            {mant_carry,prod_mant_no_carry[s+1][(c+StageWidth)*JoinWidth-1:c*JoinWidth]} += prod_mant[i] << ((InCatWidth-1)*ProdMantShifts[i]);
          end
        end

        assign prod_mant_carry[s+1][(c+StageWidth)*JoinWidth-1] = prod_mant_carry[s][(c+StageWidth)*JoinWidth-1] + mant_carry;
      end else begin : gen_denorm_products
        logic [StageWidth*JoinWidth-1:0][2*InSuperFmtManBits+1:0] prod_mant_packed;
        logic [StageWidth*JoinWidth-1:0][2*InSuperFmtManBits+1:0] mant_res_packed;

        for (genvar e = 0; e < StageWidth*JoinWidth; e++) begin : pack_prod_mant
          assign prod_mant_packed[e] = {prod_mant_carry[s][c*JoinWidth+e],prod_mant_no_carry[s][c*JoinWidth+e]};
        end

        always_comb begin
          mant_res_packed = prod_mant_packed;

          for (int unsigned i = 0; i < StageWidth*(StageWidth-1); i++) begin
            mant_res_packed += prod_mant[i] << (InCatWidth*ProdMantShifts[i]);
          end
        end

        for (genvar e = 0; e < StageWidth*JoinWidth; e++) begin : unpack_prod_mant
          assign {prod_mant_carry[s+1][c*JoinWidth+e], prod_mant_no_carry[s+1][c*JoinWidth+e]} = mant_res_packed[e];
        end
      end

      logic [StageWidth*JoinWidth*InSuperFmtExpBits:0] exp_res_packed;

      always_comb begin
        exp_res_packed = prod_exp_no_carry[s][(c+StageWidth)*JoinWidth-1:c*JoinWidth];

        if (cfg_exp_inputs_q.num_joins > s) begin
          for (int unsigned i = 0; i < StageWidth-1; i++) begin
            exp_res_packed += {prod_exp_carry[s][(c+i+1)*JoinWidth-1],{(InSuperFmtExpBits*JoinWidth){1'b0}}} << (InSuperFmtExpBits*JoinWidth*i);
          end
        end else begin
          exp_res_packed = prod_exp_no_carry[s][(c+StageWidth)*JoinWidth-1:c*JoinWidth];
        end
      end

      assign {exp_carry,prod_exp_no_carry[s+1][(c+StageWidth)*JoinWidth-1:c*JoinWidth]} = exp_res_packed;
      assign prod_exp_carry[s+1][(c+StageWidth)*JoinWidth-1] = prod_exp_carry[s][(c+StageWidth)*JoinWidth-1] + exp_carry;

      for (genvar i = c*JoinWidth; i < (c+StageWidth)*JoinWidth-1; i++) begin : assign_changed_signs
        assign prod_sign[s+1][i] = cfg_mant_inputs_q.num_joins > s ? prod_sign[s][(c+StageWidth)*JoinWidth-1] : prod_sign[s][i];
      end

      assign prod_sign[s+1][(c+StageWidth)*JoinWidth-1] = prod_sign[s][(c+StageWidth)*JoinWidth-1];
    end
  end

  logic [NrIn-1:0][2*InSuperFmtManBits-1:0] prod_mant_no_carry_d, prod_mant_no_carry_q;
  logic [NrIn-1:0][1:0]                     prod_mant_carry_d, prod_mant_carry_q;

  logic [NrIn-1:0][InSuperFmtExpBits-1:0]   prod_exp_no_carry_d, prod_exp_no_carry_q;
  logic [NrIn-1:0]                          prod_exp_carry_d, prod_exp_carry_q;

  logic [NrIn-1:0]                          prod_sign_d, prod_sign_q;

  logic                                     prod_mant_valid_d, prod_mant_valid_q;
  logic                                     prod_exp_valid_d, prod_exp_valid_q;

  dotp_cfg_t                                cfg_exp_input_products_d, cfg_exp_input_products_q;

  assign prod_mant_valid_d    = in_valid_mant_q;
  assign prod_exp_valid_d     = in_valid_exp_q;

  assign prod_mant_no_carry_d = prod_mant_no_carry[NrJoinStages];
  assign prod_mant_carry_d    = prod_mant_carry[NrJoinStages];

  assign prod_exp_no_carry_d  = prod_exp_no_carry[NrJoinStages];
  assign prod_exp_carry_d     = prod_exp_carry[NrJoinStages];

  assign prod_sign_d          = prod_sign[NrJoinStages];

  assign cfg_exp_input_products_d = cfg_exp_inputs_q;

  `AUTEUR_PIPE(cfg_exp_input_products_pipe, PipeCfg.input_path.exponent_path.input_products, dotp_cfg_t, cfg_exp_input_products_d, cfg_exp_input_products_q, prod_exp_valid_d)

  `AUTEUR_PIPE(prod_mant_no_carry_pipe, PipeCfg.input_path.mantissa_path.input_products, logic [NrIn-1:0][2*InSuperFmtManBits-1:0], prod_mant_no_carry_d, prod_mant_no_carry_q, prod_mant_valid_d)
  `AUTEUR_PIPE(prod_mant_carry_pipe   , PipeCfg.input_path.mantissa_path.input_products, logic [NrIn-1:0][1:0]                    , prod_mant_carry_d   , prod_mant_carry_q   , prod_mant_valid_d)
  `AUTEUR_PIPE(prod_exp_no_carry_pipe , PipeCfg.input_path.exponent_path.input_products, logic [NrIn-1:0][InSuperFmtExpBits-1:0]  , prod_exp_no_carry_d , prod_exp_no_carry_q , prod_exp_valid_d )
  `AUTEUR_PIPE(prod_exp_carry_pipe    , PipeCfg.input_path.exponent_path.input_products, logic [NrIn-1:0]                         , prod_exp_carry_d    , prod_exp_carry_q    , prod_exp_valid_d )
  `AUTEUR_PIPE(prod_sign_pipe         , PipeCfg.input_path.mantissa_path.input_products, logic [NrIn-1:0]                         , prod_sign_d         , prod_sign_q         , prod_mant_valid_d)

  `AUTEUR_PIPE_VALID(prod_mant_valid_pipe, PipeCfg.input_path.mantissa_path.input_products, prod_mant_valid_d, prod_mant_valid_q)
  `AUTEUR_PIPE_VALID(prod_exp_valid_pipe , PipeCfg.input_path.exponent_path.input_products, prod_exp_valid_d , prod_exp_valid_q )


  // We wait here for the mantissae

  logic [NrIn-1:0][InSuperFmtExpBits-1:0] prod_exp_no_carry_fifo_d, prod_exp_no_carry_fifo_q;
  logic [NrIn-1:0]                        prod_exp_carry_fifo_d, prod_exp_carry_fifo_q;

  logic prod_exp_valid_fifo_d, prod_exp_valid_fifo_q;

  dotp_cfg_t cfg_exp_fifo_d, cfg_exp_fifo_q;

  assign prod_exp_valid_fifo_d = prod_exp_valid_q;

  assign prod_exp_no_carry_fifo_d = prod_exp_no_carry_q;
  assign prod_exp_carry_fifo_d    = prod_exp_carry_q;

  assign cfg_exp_fifo_d = cfg_exp_input_products_q;

  `AUTEUR_PIPE_VALID(in_valid_exps_pipe, get_exp_mant_input_margin(PipeCfg), prod_exp_valid_fifo_d, prod_exp_valid_fifo_q)

  if (SyncWithFifos) begin
    `AUTEUR_FIFO(cfg_exp_fifo          , get_exp_mant_input_margin(PipeCfg), dotp_cfg_t                             , cfg_exp_fifo_d          , cfg_exp_fifo_q          , prod_exp_valid_fifo_d, prod_exp_valid_fifo_q)
    `AUTEUR_FIFO(prod_exp_no_carry_fifo, get_exp_mant_input_margin(PipeCfg), logic [NrIn-1:0][InSuperFmtExpBits-1:0], prod_exp_no_carry_fifo_d, prod_exp_no_carry_fifo_q, prod_exp_valid_fifo_d, prod_exp_valid_fifo_q)
    `AUTEUR_FIFO(prod_exp_carry_fifo   , get_exp_mant_input_margin(PipeCfg), logic [NrIn-1:0]                       , prod_exp_carry_fifo_d   , prod_exp_carry_fifo_q   , prod_exp_valid_fifo_d, prod_exp_valid_fifo_q)
  end else begin
    `AUTEUR_PIPE(cfg_exp_fifo          , get_exp_mant_input_margin(PipeCfg), dotp_cfg_t                             , cfg_exp_fifo_d          , cfg_exp_fifo_q          , prod_exp_valid_fifo_d)
    `AUTEUR_PIPE(prod_exp_no_carry_fifo, get_exp_mant_input_margin(PipeCfg), logic [NrIn-1:0][InSuperFmtExpBits-1:0], prod_exp_no_carry_fifo_d, prod_exp_no_carry_fifo_q, prod_exp_valid_fifo_d)
    `AUTEUR_PIPE(prod_exp_carry_fifo   , get_exp_mant_input_margin(PipeCfg), logic [NrIn-1:0]                       , prod_exp_carry_fifo_d   , prod_exp_carry_fifo_q   , prod_exp_valid_fifo_d)
  end

  logic [NrBlocks-1:0]                           x_scale_sign_fifo_d, w_scale_sign_fifo_d, x_scale_sign_fifo_q, w_scale_sign_fifo_q;
  logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0] x_scale_exp_fifo_d, w_scale_exp_fifo_d, x_scale_exp_fifo_q, w_scale_exp_fifo_q;
  logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0] x_scale_mant_fifo_d, w_scale_mant_fifo_d, x_scale_mant_fifo_q, w_scale_mant_fifo_q;

  fp_flags_t [NrBlocks-1:0] x_scale_flags_fifo_d, w_scale_flags_fifo_d, x_scale_flags_fifo_q, w_scale_flags_fifo_q;

  logic in_valid_mant_scales_fifo;
  logic in_valid_exp_scales_fifo;

  for (genvar b = 0; b < NrBlocks; b++) begin : assign_scales_fifo_inputs
    assign x_scale_sign_fifo_d[b] = x_scale_i[b].sign;
    assign x_scale_exp_fifo_d[b]  = x_scale_i[b].exponent;
    assign x_scale_mant_fifo_d[b] = x_scale_i[b].mantissa;
    assign w_scale_sign_fifo_d[b] = w_scale_i[b].sign;
    assign w_scale_exp_fifo_d[b]  = w_scale_i[b].exponent;
    assign w_scale_mant_fifo_d[b] = w_scale_i[b].mantissa;
  end

  assign x_scale_flags_fifo_d = x_scale_flags_i;
  assign w_scale_flags_fifo_d = w_scale_flags_i;

  // These pipes are here only to simplify the code, hopefully the synthesis tool will merge these with the one in the join stages
  `AUTEUR_PIPE_VALID(in_valid_mant_scales_fifo_pipe, get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, in_valid_i, in_valid_mant_scales_fifo)
  `AUTEUR_PIPE_VALID(in_valid_exp_scales_fifo_pipe , get_exp_scales_inputs_margin(PipeCfg)  - ScalesDelay, in_valid_i, in_valid_exp_scales_fifo )

  if (SyncWithFifos) begin
    `AUTEUR_FIFO(x_scale_sign_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0]                          , x_scale_sign_fifo_d , x_scale_sign_fifo_q , scale_valid_i, in_valid_mant_scales_fifo)
    `AUTEUR_FIFO(x_scale_exp_fifo  , get_exp_scales_inputs_margin(PipeCfg)  - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0], x_scale_exp_fifo_d  , x_scale_exp_fifo_q  , scale_valid_i, in_valid_exp_scales_fifo )
    `AUTEUR_FIFO(x_scale_mant_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0], x_scale_mant_fifo_d , x_scale_mant_fifo_q , scale_valid_i, in_valid_mant_scales_fifo)
    `AUTEUR_FIFO(x_scale_flags_fifo, get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, fp_flags_t [NrBlocks-1:0]                     , x_scale_flags_fifo_d, x_scale_flags_fifo_q, scale_valid_i, in_valid_mant_scales_fifo)
  end else begin
    `AUTEUR_PIPE(x_scale_sign_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0]                          , x_scale_sign_fifo_d , x_scale_sign_fifo_q , scale_valid_i)
    `AUTEUR_PIPE(x_scale_exp_fifo  , get_exp_scales_inputs_margin(PipeCfg)  - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0], x_scale_exp_fifo_d  , x_scale_exp_fifo_q  , scale_valid_i)
    `AUTEUR_PIPE(x_scale_mant_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0], x_scale_mant_fifo_d , x_scale_mant_fifo_q , scale_valid_i)
    `AUTEUR_PIPE(x_scale_flags_fifo, get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, fp_flags_t [NrBlocks-1:0]                     , x_scale_flags_fifo_d, x_scale_flags_fifo_q, scale_valid_i)
  end

  if (SyncWithFifos) begin
    `AUTEUR_FIFO(w_scale_sign_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0]                          , w_scale_sign_fifo_d , w_scale_sign_fifo_q , scale_valid_i, in_valid_mant_scales_fifo)
    `AUTEUR_FIFO(w_scale_exp_fifo  , get_exp_scales_inputs_margin(PipeCfg)  - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0], w_scale_exp_fifo_d  , w_scale_exp_fifo_q  , scale_valid_i, in_valid_exp_scales_fifo )
    `AUTEUR_FIFO(w_scale_mant_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0], w_scale_mant_fifo_d , w_scale_mant_fifo_q , scale_valid_i, in_valid_mant_scales_fifo)
    `AUTEUR_FIFO(w_scale_flags_fifo, get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, fp_flags_t [NrBlocks-1:0]                     , w_scale_flags_fifo_d, w_scale_flags_fifo_q, scale_valid_i, in_valid_mant_scales_fifo)
  end else begin
    `AUTEUR_PIPE(w_scale_sign_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0]                          , w_scale_sign_fifo_d , w_scale_sign_fifo_q , scale_valid_i)
    `AUTEUR_PIPE(w_scale_exp_fifo  , get_exp_scales_inputs_margin(PipeCfg)  - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0], w_scale_exp_fifo_d  , w_scale_exp_fifo_q  , scale_valid_i)
    `AUTEUR_PIPE(w_scale_mant_fifo , get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0], w_scale_mant_fifo_d , w_scale_mant_fifo_q , scale_valid_i)
    `AUTEUR_PIPE(w_scale_flags_fifo, get_mant_scales_inputs_margin(PipeCfg) - ScalesDelay, fp_flags_t [NrBlocks-1:0]                     , w_scale_flags_fifo_d, w_scale_flags_fifo_q, scale_valid_i)
  end

  //Movable registers for the scales
  logic [NrBlocks-1:0]                           x_scale_sign_q, w_scale_sign_q;
  logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0] x_scale_exp_q, w_scale_exp_q;
  logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0] x_scale_mant_q, w_scale_mant_q;

  fp_flags_t [NrBlocks-1:0] x_scale_flags_q, w_scale_flags_q;

  logic in_valid_mant_scales;
  logic in_valid_exp_scales;

  `AUTEUR_PIPE_VALID(in_valid_mant_scales_pipe, PipeCfg.scale_path.mantissa_path.inputs, in_valid_mant_scales_fifo, in_valid_mant_scales)
  `AUTEUR_PIPE_VALID(in_valid_exp_scales_pipe , PipeCfg.scale_path.exponent_path.inputs, in_valid_exp_scales_fifo , in_valid_exp_scales )

  `AUTEUR_PIPE(x_scale_sign_pipe , PipeCfg.scale_path.mantissa_path.inputs, logic [NrBlocks-1:0]                          , x_scale_sign_fifo_q , x_scale_sign_q , in_valid_mant_scales_fifo)
  `AUTEUR_PIPE(x_scale_exp_pipe  , PipeCfg.scale_path.exponent_path.inputs, logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0], x_scale_exp_fifo_q  , x_scale_exp_q  , in_valid_exp_scales_fifo )
  `AUTEUR_PIPE(x_scale_mant_pipe , PipeCfg.scale_path.mantissa_path.inputs, logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0], x_scale_mant_fifo_q , x_scale_mant_q , in_valid_mant_scales_fifo)
  `AUTEUR_PIPE(x_scale_flags_pipe, PipeCfg.scale_path.mantissa_path.inputs, fp_flags_t [NrBlocks-1:0]                     , x_scale_flags_fifo_q, x_scale_flags_q, in_valid_mant_scales_fifo)

  `AUTEUR_PIPE(w_scale_sign_pipe , PipeCfg.scale_path.mantissa_path.inputs, logic [NrBlocks-1:0]                          , w_scale_sign_fifo_q , w_scale_sign_q , in_valid_mant_scales_fifo)
  `AUTEUR_PIPE(w_scale_exp_pipe  , PipeCfg.scale_path.exponent_path.inputs, logic [NrBlocks-1:0][ScaleSuperFmtExpBits-1:0], w_scale_exp_fifo_q  , w_scale_exp_q  , in_valid_exp_scales_fifo )
  `AUTEUR_PIPE(w_scale_mant_pipe , PipeCfg.scale_path.mantissa_path.inputs, logic [NrBlocks-1:0][ScaleSuperFmtManBits-1:0], w_scale_mant_fifo_q , w_scale_mant_q , in_valid_mant_scales_fifo)
  `AUTEUR_PIPE(w_scale_flags_pipe, PipeCfg.scale_path.mantissa_path.inputs, fp_flags_t [NrBlocks-1:0]                     , w_scale_flags_fifo_q, w_scale_flags_q, in_valid_mant_scales_fifo)


  logic [NrBlocks-1:0]  scale_is_infinity_d, scale_is_infinity_q,
                        scale_is_nan_d, scale_is_nan_q;

  logic [NrBlocks-1:0]  scale_prod_any_positive_infinity_d, scale_prod_any_negative_infinity_d, scale_prod_any_positive_infinity_q, scale_prod_any_negative_infinity_q,
                        scale_prod_any_zero_d, scale_prod_any_zero_q;

  always_comb begin : detect_scale_exceptions
    scale_is_infinity_d                = '0;
    scale_is_nan_d                     = '0;
    scale_prod_any_positive_infinity_d = '0;
    scale_prod_any_negative_infinity_d = '0;
    scale_prod_any_zero_d              = '0;

    for (int unsigned b = 0; b < NrBlocks; b++) begin
      scale_is_infinity_d[b] = x_scale_flags_q[b].is_infinity | w_scale_flags_q[b].is_infinity;
      scale_is_nan_d[b]      = x_scale_flags_q[b].is_nan | w_scale_flags_q[b].is_nan | (x_scale_flags_q[b].is_infinity & w_scale_flags_q[b].is_zero) | (w_scale_flags_q[b].is_infinity & x_scale_flags_q[b].is_zero);

      scale_prod_any_positive_infinity_d[b] = (x_scale_flags_q[b].is_infinity | w_scale_flags_q[b].is_infinity) & (x_scale_sign_q[b] == w_scale_sign_q[b]);
      scale_prod_any_negative_infinity_d[b] = (x_scale_flags_q[b].is_infinity | w_scale_flags_q[b].is_infinity) & (x_scale_sign_q[b] ^ w_scale_sign_q[b]);
      scale_prod_any_zero_d[b]              = (x_scale_flags_q[b].is_zero | w_scale_flags_q[b].is_zero);
    end
  end

  `AUTEUR_PIPE(scale_is_infinity_pipe               , get_scale_flags_delay(PipeCfg), logic [NrBlocks-1:0], scale_is_infinity_d               , scale_is_infinity_q               , in_valid_mant_scales)
  `AUTEUR_PIPE(scale_is_nan_pipe                    , get_scale_flags_delay(PipeCfg), logic [NrBlocks-1:0], scale_is_nan_d                    , scale_is_nan_q                    , in_valid_mant_scales)
  `AUTEUR_PIPE(scale_prod_any_positive_infinity_pipe, get_scale_flags_delay(PipeCfg), logic [NrBlocks-1:0], scale_prod_any_positive_infinity_d, scale_prod_any_positive_infinity_q, in_valid_mant_scales)
  `AUTEUR_PIPE(scale_prod_any_negative_infinity_pipe, get_scale_flags_delay(PipeCfg), logic [NrBlocks-1:0], scale_prod_any_negative_infinity_d, scale_prod_any_negative_infinity_q, in_valid_mant_scales)
  `AUTEUR_PIPE(scale_prod_any_zero_pipe             , get_scale_flags_delay(PipeCfg), logic [NrBlocks-1:0], scale_prod_any_zero_d             , scale_prod_any_zero_q             , in_valid_mant_scales)


  logic [NrIn-1:0][2*InSuperFmtManBits-1:0] in_prod_mant_no_carry;
  logic [NrIn-1:0][1:0]                     in_prod_mant_carry;
  logic [NrIn-1:0][InSuperFmtExpBits-1:0]   in_prod_exp_no_carry;
  logic [NrIn-1:0]                          in_prod_exp_carry;
  logic [NrIn-1:0]                          in_prod_sign;

  assign in_prod_mant_no_carry = prod_mant_no_carry_q;
  assign in_prod_mant_carry    = prod_mant_carry_q;

  assign in_prod_exp_no_carry  = prod_exp_no_carry_fifo_q;
  assign in_prod_exp_carry     = prod_exp_carry_fifo_q;
  assign in_prod_sign          = prod_sign_q;


  logic [NrBlocks-1:0][2*ScaleSuperFmtManBits+1:0] scale_prod_mant_d, scale_prod_mant_q;
  logic [NrBlocks-1:0][ScaleSuperFmtExpBits:0]     scale_prod_exp_d, scale_prod_exp_q;
  logic [NrBlocks-1:0]                             scale_prod_sign_d, scale_prod_sign_q;

  logic                                            scale_prod_mant_valid_d, scale_prod_mant_valid_q;
  logic                                            scale_prod_exp_valid_d, scale_prod_exp_valid_q;

  for (genvar b = 0; b < NrBlocks; b++) begin : assign_scale_products
    logic x_scales_lead;
    logic w_scales_lead;

    assign x_scales_lead   = ~x_scale_flags_q[b].is_denormal;
    assign w_scales_lead   = ~w_scale_flags_q[b].is_denormal;

    assign scale_prod_mant_d[b] = {x_scales_lead,x_scale_mant_q[b]}*{w_scales_lead,w_scale_mant_q[b]};
    assign scale_prod_exp_d[b]  = x_scale_exp_q[b] + w_scale_exp_q[b];
    assign scale_prod_sign_d[b] = x_scale_sign_q[b] ^ w_scale_sign_q[b];
  end

  assign scale_prod_mant_valid_d = in_valid_mant_scales;
  assign scale_prod_exp_valid_d  = in_valid_exp_scales;

  `AUTEUR_PIPE(scale_prod_mant_pipe, PipeCfg.scale_path.mantissa_path.scale_product, logic [NrBlocks-1:0][2*ScaleSuperFmtManBits+1:0], scale_prod_mant_d, scale_prod_mant_q, scale_prod_mant_valid_d)
  `AUTEUR_PIPE(scale_prod_exp_pipe , PipeCfg.scale_path.exponent_path.scale_product, logic [NrBlocks-1:0][ScaleSuperFmtExpBits:0]    , scale_prod_exp_d , scale_prod_exp_q , scale_prod_exp_valid_d )
  `AUTEUR_PIPE(scale_prod_sign_pipe, PipeCfg.scale_path.mantissa_path.scale_product, logic [NrBlocks-1:0]                            , scale_prod_sign_d, scale_prod_sign_q, scale_prod_mant_valid_d)

  `AUTEUR_PIPE_VALID(scale_prod_mant_valid_pipe, PipeCfg.scale_path.mantissa_path.scale_product, scale_prod_mant_valid_d, scale_prod_mant_valid_q)
  `AUTEUR_PIPE_VALID(scale_prod_exp_valid_pipe , PipeCfg.scale_path.exponent_path.scale_product, scale_prod_exp_valid_d , scale_prod_exp_valid_q )


  function automatic int unsigned get_narrow_tree_depth();
    int unsigned res = 0;

    for (int unsigned s = 0; s < NrJoinsPerStageWidth; s++) begin
      res += cf_math_pkg::idx_width(NrJoinsPerStage[s]);
    end

    return res;
  endfunction

  function automatic int unsigned get_auctual_stage(input int unsigned depth);
    int unsigned res = 0;
    int unsigned acc = 0;

    for (int unsigned s = 0; s < NrJoinsPerStageWidth; s++) begin
      acc += cf_math_pkg::idx_width(NrJoinsPerStage[NrJoinsPerStageWidth-s-1]);

      if (depth < acc) begin
        return res;
      end else begin
        res += 1;
      end
    end

    return res;
  endfunction

  localparam int unsigned NarrowTreeDepth = get_narrow_tree_depth();

  // This parameter represents how many MaxInWidth elements fit into one block: number of elements that fit perfectly + leftover left + leftover right
  localparam int unsigned NrMaxElementsPerBlock = BlockSize / MaxInWidth + 2;

  logic [NrBlocks-1:0][MaxInWidth-1:0][InSuperFmtExpBits:0]                            max_in_prod_exps;
  logic [NrBlocks-1:0][NrMaxElementsPerBlock-1:0][MaxInWidth-1:0][InSuperFmtExpBits:0] in_shifts_wrt_in_d, in_shifts_wrt_in_q;


  // This function generates the table that contains the indexes of the last comparators for each format.
  // For example, in a format with no joins every single comparator is the last one, while in a format that requires one join only odd comparators are marked as final
  typedef int unsigned node_table_t [NrJoinStages:0][MaxInWidth-1:0];

  function automatic node_table_t gen_max_tree_last_comp();
    int unsigned res [NrJoinStages:0][MaxInWidth-1:0] = '{default: MaxInWidth-1}; // MaxInWidth-1 will always be a last comparator, regardless of the format

    for (int unsigned i = 0; i <= NrJoinStages; i++) begin
      for (int unsigned c = 0; c < MaxInWidth; c++) begin
        if ((c+1)%(LeadingBitPositions[i]) == 0) begin
          res[i][c] = c;
        end
      end
    end

    return res;
  endfunction

  function automatic int unsigned get_block_offset(input int unsigned block);
    int unsigned res = 0;

    for (int unsigned b = 0; b < block; b++) begin
      res += (BlockSize + b * MaxInWidth / NrBlocks) / MaxInWidth;
    end

    return res * MaxInWidth;
  endfunction

  typedef int unsigned element_index_t [NrJoinStages:0];

  // This function returns the element index (inside a MaxInWidth segment) at which starts the first element overlapping with the next block
  function automatic element_index_t gen_first_element_index(input int unsigned leftover_initial);
    int unsigned res [NrJoinStages:0] = '{default: '0};

    if (leftover_initial != 0) begin
      for (int unsigned f = 0; f <= NrJoinStages; f++) begin
        res[f] = MaxInWidth - ((leftover_initial + LeadingBitPositions[f] - 1) / LeadingBitPositions[f] * LeadingBitPositions[f]);
      end
    end

    return res;
  endfunction

  // This function returns the element index (inside a MaxInWidth segment) at which ends the last element overlapping with the previous block
  function automatic element_index_t gen_last_element_index(input int unsigned leftover_final);
    int unsigned res [NrJoinStages:0] = '{default: '0};

    if (leftover_final != 0) begin
      for (int unsigned f = 0; f <= NrJoinStages; f++) begin
        res[f] = ((leftover_final + LeadingBitPositions[f] - 1) / LeadingBitPositions[f] * LeadingBitPositions[f]);
      end
    end

    return res;
  endfunction

  function automatic int unsigned get_subtree_stride(input int unsigned depth);
    int unsigned remaining_depth = depth;
    int unsigned subtree_stages;

    for (int unsigned s = 0; s < NrJoinsPerStageWidth; s++) begin
      subtree_stages = cf_math_pkg::idx_width(NrJoinsPerStage[NrJoinsPerStageWidth-s-1]);

      if (remaining_depth < subtree_stages) begin
        return 2**remaining_depth;
      end else begin
        remaining_depth -= subtree_stages;
      end
    end

    return 1;
  endfunction

  localparam int unsigned MaxTreeLastComp [NrJoinStages:0][MaxInWidth-1:0] = gen_max_tree_last_comp();

  // Find the maximum exponent for each MX block
  for (genvar b = 0; b < NrBlocks; b++) begin : gen_blocks_max_trees
    // Number of maximum-width elements in a block.
    // Note that if the number of stages is not a power of 2 (for example when we want to merge 3 FP4 into one FP8) this may end up being non-integer
    // FIXME? We could make this equal to NrMaxElementsPerBlock
    localparam int unsigned BlockSizeMax    = 2 ** $clog2((BlockSize + MaxInWidth - 1) / MaxInWidth);
    // The first multiple of MaxInWidth that is >= BlockSize * b
    localparam int unsigned BlockOffset     = (BlockSize * b + MaxInWidth - 1) / MaxInWidth * MaxInWidth;
    localparam int unsigned BlockBoundaryLow   = BlockSize * b;
    localparam int unsigned BlockBoundaryHigh   = BlockSize * (b+1);
    // Here "aligned" means with respect to MaxInWidth
    localparam int unsigned BlockBoundaryLowAligned = BlockBoundaryLow / MaxInWidth * MaxInWidth;
    localparam int unsigned BlockBoundaryHighAligned = (BlockBoundaryHigh + MaxInWidth - 1) / MaxInWidth * MaxInWidth;
    localparam int unsigned LeftoverInitial = BlockOffset - b * BlockSize;
    localparam int unsigned LeftoverFinal   = BlockOffset + (BlockSize - LeftoverInitial + MaxInWidth - 1) / MaxInWidth * MaxInWidth - (b+1) * BlockSize;
    // This accounts for the extra comparators we may need when joining formats
    localparam int unsigned ActualBlockSize = (BlockSize / MaxInWidth + (LeftoverInitial != 0) + (LeftoverFinal != 0)) * MaxInWidth;
    localparam int unsigned ActualNrMaxElements = NrMaxElementsPerBlock - (LeftoverInitial == 0) - (LeftoverFinal == 0);
    localparam int unsigned FirstElementIndex [NrJoinStages:0] = gen_first_element_index(LeftoverInitial);
    localparam int unsigned LastElementIndex [NrJoinStages:0] = gen_last_element_index(LeftoverFinal);
    // We assume no supported input format can have more exponent bits than the output super format
    // max_in_prod_exps_tree_stages uses InSuperFmtExpBits+1 bits rather than InSuperFmtExpBits since the surplus bias has not been subtracted yet
    logic [$clog2(BlockSizeMax):0][BlockSizeMax-1:0][MaxInWidth-1:0][InSuperFmtExpBits:0] max_in_prod_exps_tree_stages;
    logic [NarrowTreeDepth:0][MaxInWidth-1:0][InSuperFmtExpBits:0] max_in_prod_exps_narrow_tree_stages;

    // FIXME: Here we mask overlapping blocks depending on the format. Could be more convenient to simply not mask anything at all. This needs some power evaluations.
    for (genvar n = 0; n < ActualBlockSize; n += MaxInWidth) begin : gen_max_tree_initial_nodes
      for (genvar e = 0; e < MaxInWidth; e++) begin : assign_elements
        // We don't need any special mapping if we are completely within the block boundaries
        if (BlockOffset + n + MaxInWidth <= BlockBoundaryHigh) begin
          assign max_in_prod_exps_tree_stages[0][n/MaxInWidth][e] = {in_prod_exp_carry[n+e+BlockOffset],in_prod_exp_no_carry[n+e+BlockOffset]};
        end else begin
          // First assign blocks overlapping with the following block (if any)
          if (BlockOffset + n + e < BlockBoundaryHigh) begin
            // Elements within the current block
            assign max_in_prod_exps_tree_stages[0][n/MaxInWidth][e] = {in_prod_exp_carry[n+e+BlockOffset],in_prod_exp_no_carry[n+e+BlockOffset]};
          end else if (BlockOffset + n + e < BlockBoundaryHighAligned) begin
            // Only assign elements from the adjacent block if the format is wide enough, otherwise tie to zero
            assign max_in_prod_exps_tree_stages[0][n/MaxInWidth][e] = e < LastElementIndex[cfg_exp_fifo_q.num_joins] ? {in_prod_exp_carry[n+e+BlockOffset],in_prod_exp_no_carry[n+e+BlockOffset]} : '0;
          end else if (e < MaxInWidth - LeftoverInitial) begin
            // Assign blocks overlapping with the previous block (if any)
            // FIXME: this may not work with some very exotic NrJoinsPerStage/BlockSize combinations
            assign max_in_prod_exps_tree_stages[0][n/MaxInWidth][e] = e >= FirstElementIndex[cfg_exp_fifo_q.num_joins] ? {in_prod_exp_carry[BlockBoundaryLowAligned + e],in_prod_exp_no_carry[BlockBoundaryLowAligned + e]} : '0;
          end else begin
            // The remaining elements at the beginning of the block, always nonzero
            assign max_in_prod_exps_tree_stages[0][n/MaxInWidth][e] = {in_prod_exp_carry[BlockBoundaryLowAligned + e],in_prod_exp_no_carry[BlockBoundaryLowAligned + e]};
          end
        end
      end
    end

    // The max tree is generated with respect to the largest supported input format (i.e., each node compares MaxInWidth elements regardless of the format)
    // If the input format is not the largest one, we manipulate the comparators' carry in to adjust the format width
    for (genvar s = 0; s < $clog2(BlockSizeMax); s++) begin : gen_max_tree
      for (genvar n = 0; n < (ActualBlockSize+MaxInWidth*2**s-1)/(MaxInWidth*2**s); n+=2) begin : gen_nodes

        // Generate a comparison unless there is a leftover node. In this case generate a bye (i.e., skip the comparison)
        if ((ActualBlockSize+MaxInWidth*2**s-1)/(MaxInWidth*2**s) - n != 1) begin : gen_comparison
          logic [MaxInWidth-1:0][1:0] comp_carry_out;

          for (genvar c = 0; c < MaxInWidth; c++) begin : gen_comparators
            logic [1:0] comp_carry_in;

            // Do not consider the carry in if this is the last comparator
            // Without this, synthesizing this line results in an out-of-bounds index error (even though this can't actually happen!)
            if (c != MaxInWidth-1) begin
              always_comb begin : assign_comp_carry_in
                comp_carry_in[0] = comp_carry_out[c+1][0];
                comp_carry_in[1] = comp_carry_out[c+1][1];

                for (int unsigned i = 0; i < MaxInWidth; i++) begin
                  if (c == MaxTreeLastComp[cfg_exp_fifo_q.num_joins][i]) begin
                    comp_carry_in[0] = 1'b0;
                    comp_carry_in[1] = 1'b0;
                  end
                end
              end
            end else begin
              assign comp_carry_in[0] = 1'b0;
              assign comp_carry_in[1] = 1'b0;
            end

            assign comp_carry_out[c][0] = {comp_carry_in[0],max_in_prod_exps_tree_stages[s][n][c]} >= {comp_carry_in[1],max_in_prod_exps_tree_stages[s][n+1][c]};
            assign comp_carry_out[c][1] = {comp_carry_in[0],max_in_prod_exps_tree_stages[s][n][c]} <= {comp_carry_in[1],max_in_prod_exps_tree_stages[s][n+1][c]};

            assign max_in_prod_exps_tree_stages[s+1][n>>1][c] = {comp_carry_in[0],max_in_prod_exps_tree_stages[s][n][c]} >= {comp_carry_in[1],max_in_prod_exps_tree_stages[s][n+1][c]} ? max_in_prod_exps_tree_stages[s][n][c] : max_in_prod_exps_tree_stages[s][n+1][c];
          end
        end else begin : gen_bye
          assign max_in_prod_exps_tree_stages[s+1][n>>1] = max_in_prod_exps_tree_stages[s][n];
        end
      end
    end

    assign max_in_prod_exps_narrow_tree_stages[0] = max_in_prod_exps_tree_stages[$clog2(BlockSizeMax)][0];

    // If we are not using the widest available format, we need additional (narrower) stages to compute the actual maximum
    for (genvar s = 0; s < NarrowTreeDepth; s++) begin : gen_narrow_max_tree
      localparam int unsigned ActualStage = get_auctual_stage(s);
      localparam int unsigned NodeWidth = get_max_width(NrJoinsPerStage, NrJoinStages-1-ActualStage);
      localparam int unsigned StageWidth = NrJoinsPerStage[NrJoinStages-1-ActualStage];
      localparam int unsigned ActualWidth = NodeWidth * StageWidth;
      localparam int unsigned SubtreeStride = get_subtree_stride(s);
      localparam int unsigned ReplicationBound = 2*NodeWidth*SubtreeStride < ActualWidth ? 2*NodeWidth*SubtreeStride : ActualWidth;

      for (genvar n = 0; n < ActualWidth; n+=2*NodeWidth*SubtreeStride) begin : gen_nodes
        if (ActualWidth - n != NodeWidth) begin : gen_comparison
          logic [NodeWidth-1:0][1:0] comp_carry_out;

          for (genvar c = 0; c < NodeWidth; c++) begin : gen_comparators
            logic [1:0] comp_carry_in;

            if (c != NodeWidth-1) begin
              always_comb begin : assign_comp_carry_in
                comp_carry_in[0] = comp_carry_out[c+1][0];
                comp_carry_in[1] = comp_carry_out[c+1][1];

                for (int unsigned i = 0; i < MaxInWidth; i++) begin
                  if (c == MaxTreeLastComp[cfg_exp_fifo_q.num_joins][i]) begin
                    comp_carry_in[0] = 1'b0;
                    comp_carry_in[1] = 1'b0;
                  end
                end
              end
            end else begin
              assign comp_carry_in[0] = ActualStage >= (NrJoinStages-cfg_exp_fifo_q.num_joins);
              assign comp_carry_in[1] = 1'b0;
            end

            assign comp_carry_out[c][0] = {comp_carry_in[0],max_in_prod_exps_narrow_tree_stages[s][n+c]} >= {comp_carry_in[1],max_in_prod_exps_narrow_tree_stages[s][n+NodeWidth*SubtreeStride+c]};
            assign comp_carry_out[c][1] = {comp_carry_in[0],max_in_prod_exps_narrow_tree_stages[s][n+c]} <= {comp_carry_in[1],max_in_prod_exps_narrow_tree_stages[s][n+NodeWidth*SubtreeStride+c]};

            assign max_in_prod_exps_narrow_tree_stages[s+1][n+c] = {comp_carry_in[0],max_in_prod_exps_narrow_tree_stages[s][n+c]} >= {comp_carry_in[1],max_in_prod_exps_narrow_tree_stages[s][n+NodeWidth*SubtreeStride+c]} ? max_in_prod_exps_narrow_tree_stages[s][n+c] : max_in_prod_exps_narrow_tree_stages[s][n+NodeWidth*SubtreeStride+c];

            for (genvar nn = NodeWidth; nn < ReplicationBound; nn += NodeWidth) begin : replicate_results
              assign max_in_prod_exps_narrow_tree_stages[s+1][n+nn+c] = ActualStage>=(NrJoinStages-cfg_exp_fifo_q.num_joins) ? max_in_prod_exps_narrow_tree_stages[s][n+nn+c] : max_in_prod_exps_narrow_tree_stages[s+1][n+c];
            end

          end
        end else begin : gen_bye
          assign max_in_prod_exps_narrow_tree_stages[s+1][n] = max_in_prod_exps_narrow_tree_stages[s][n];
        end
      end

      // Here we assign the nodes that do not need a comparison, as they only replicate the values of the previous nodes
      for (genvar nn = ActualWidth; nn + ActualWidth <= MaxInWidth; nn+=ActualWidth) begin : replicate_nodes
        assign max_in_prod_exps_narrow_tree_stages[s+1][nn+:ActualWidth] = ActualStage>=(NrJoinStages-cfg_exp_fifo_q.num_joins) ? max_in_prod_exps_narrow_tree_stages[s][nn+:ActualWidth] : max_in_prod_exps_narrow_tree_stages[s+1][0+:ActualWidth];
      end

    end

    assign max_in_prod_exps[b] = max_in_prod_exps_narrow_tree_stages[NarrowTreeDepth];

    // Now that we have the maximum exponent:
    //  - we use it to calculate the shifts for each of the elements
    //  - we calculate the actual exponent value (using OutSuperFmtExpBits) and use it to compute the shift with respect to y_i
    for (genvar i = 0; i < ActualNrMaxElements; i++) begin : assign_shifts
      // FIXME: it could be more convenient to simply find the maximum value across all overlapping MaxInWidth segments, regardless of the format. Need to check if the current workaround brings any appreciable power advantage.

      logic [MaxInWidth-1:0][InSuperFmtExpBits:0] exp_packed;

      if (i == 0 && LeftoverInitial != 0) begin
        for (genvar e = 0; e < MaxInWidth; e++) begin
          assign exp_packed[e] = e >= FirstElementIndex[cfg_exp_fifo_q.num_joins] ? {in_prod_exp_carry[i*MaxInWidth+e+BlockBoundaryLowAligned],in_prod_exp_no_carry[i*MaxInWidth+e+BlockBoundaryLowAligned]} : '0;
        end
      end else if (i == ActualNrMaxElements && LeftoverFinal != 0) begin
        for (genvar e = 0; e < MaxInWidth; e++) begin
          assign exp_packed[e] = e < LastElementIndex[cfg_exp_fifo_q.num_joins] ? {in_prod_exp_carry[i*MaxInWidth+e+BlockBoundaryLowAligned],in_prod_exp_no_carry[i*MaxInWidth+e+BlockBoundaryLowAligned]} : '0;
        end
      end else begin
        for (genvar e = 0; e < MaxInWidth; e++) begin
          assign exp_packed[e] = {in_prod_exp_carry[i*MaxInWidth+e+BlockBoundaryLowAligned],in_prod_exp_no_carry[i*MaxInWidth+e+BlockBoundaryLowAligned]};
        end
      end

      assign in_shifts_wrt_in_d[b][i] = max_in_prod_exps[b] - exp_packed;
    end
  end


  logic [NrBlocks-1:0][MaxInWidth*InSuperFmtExpBits:0] max_in_prod_exps_norm_wide;

  logic [NrBlocks-1:0][OutSuperFmtExpBits:0]           max_in_prod_exps_norm_wide_pad,
                                                       scale_prod_exp_pad;

  logic [NrBlocks-1:0][OutSuperFmtExpBits+1:0]         inputs_max_exp_norm;
  logic [NrBlocks-1:0][OutSuperFmtExpBits+1:0]         scale_exp_norm;

  logic [NrBlocks-1:0][OutSuperFmtExpBits+1:0]         in_scale_prod_exp_norm_d;

  logic [OutSuperFmtExpBits+1:0]                       absolute_max_exp_d, absolute_max_exp_q;

  logic [NrBlocks-1:0][OutSuperFmtExpBits+1:0]         scale_shift_adj_d, scale_shift_adj_q;

  logic                                                maximum_exponent_valid_d, maximum_exponent_valid_q;

  dotp_cfg_t                                           cfg_exp_max_exp_d, cfg_exp_max_exp_q;

  // Since the maximum exponent of each block is split into MaxInWidth segments, here we pack it into a single variable
  for (genvar b = 0; b < NrBlocks; b++) begin : assign_max_in_prod_exps_norm_wide
    always_comb begin : assign_block_max_in_prod_exps_norm_wide
      max_in_prod_exps_norm_wide[b] = '0;

      for (int unsigned e = 0; e < MaxInWidth; e++) begin
        // Actual (nonconstant) loop bound, put inside the body of the loop to avoid synthesis problems
        if (e >= LeadingBitPositions[cfg_exp_fifo_q.num_joins]) begin
          break;
        end

        max_in_prod_exps_norm_wide[b][e*InSuperFmtExpBits+:InSuperFmtExpBits] = max_in_prod_exps[b][e][InSuperFmtExpBits-1:0];
        max_in_prod_exps_norm_wide[b][MaxInWidth*InSuperFmtExpBits-:1]        = max_in_prod_exps[b][e][InSuperFmtExpBits-:1];
      end

      for (int unsigned i = MaxInWidth*InSuperFmtExpBits-1; i >= InSuperFmtExpBits; i--) begin
        // Actual (nonconstant) loop bound, just like the previous one
        if (i < LeadingBitPositions[cfg_exp_fifo_q.num_joins]*InSuperFmtExpBits) begin
          break;
        end

        max_in_prod_exps_norm_wide[b][i] = ~max_in_prod_exps_norm_wide[b][MaxInWidth*InSuperFmtExpBits];
      end
    end

    // Pad max_in_prod_exps_norm_wide and scale_prod_exp if they are shorter than OutSuperFmtExpBits
    if (MaxInWidth*InSuperFmtExpBits < OutSuperFmtExpBits) begin
      assign max_in_prod_exps_norm_wide_pad[b] = {max_in_prod_exps_norm_wide[b][MaxInWidth*InSuperFmtExpBits-:2],{(OutSuperFmtExpBits-MaxInWidth*InSuperFmtExpBits){1'b0}},max_in_prod_exps_norm_wide[b][MaxInWidth*InSuperFmtExpBits-2:0]};
    end else begin
      // Here we assume an overflowing exponent is always representable with OutSuperFmtExpBits+1 bits
      assign max_in_prod_exps_norm_wide_pad[b] = {max_in_prod_exps_norm_wide[b][MaxInWidth*InSuperFmtExpBits],max_in_prod_exps_norm_wide[b][OutSuperFmtExpBits-1],max_in_prod_exps_norm_wide[b][OutSuperFmtExpBits-2:0]};
    end

    if (ScaleSuperFmtExpBits < OutSuperFmtExpBits) begin
      assign scale_prod_exp_pad[b] = {scale_prod_exp_q[b][ScaleSuperFmtExpBits-:2],{(OutSuperFmtExpBits-ScaleSuperFmtExpBits){1'b0}},scale_prod_exp_q[b][ScaleSuperFmtExpBits-2:0]};
    end else begin
      assign scale_prod_exp_pad[b] = scale_prod_exp_q[b][ScaleSuperFmtExpBits-:OutSuperFmtExpBits+1];
    end

    // Again, here we assume no valid input format can have more exponent bits than the output super format
    assign inputs_max_exp_norm[b] = max_in_prod_exps_norm_wide_pad[b] - OutSuperFmtBias;

    // We need to make this signed in case scale exponent products end up being smaller than the output format bias
    assign scale_exp_norm[b]                  = scale_prod_exp_pad[b] - OutSuperFmtBias;
    assign in_scale_prod_exp_norm_d[b]        = inputs_max_exp_norm[b] + scale_exp_norm[b] - OutSuperFmtBias;
  end

  // We now find the absolue maximum exponent and use it to calculate the shift adjustments
  always_comb begin : assign_absolute_max_exp
    absolute_max_exp_d = 1 << (OutSuperFmtExpBits+1);

    for (int unsigned b = 0; b < NrBlocks; b++) begin
      if (signed'(in_scale_prod_exp_norm_d[b]) > signed'(absolute_max_exp_d)) begin
        absolute_max_exp_d = in_scale_prod_exp_norm_d[b];
      end
    end
  end

  for (genvar b = 0; b < NrBlocks; b++) begin : assign_scale_shift_adj
    assign scale_shift_adj_d[b] = absolute_max_exp_d - in_scale_prod_exp_norm_d[b];
  end

  assign maximum_exponent_valid_d = prod_exp_valid_fifo_q;

  assign cfg_exp_max_exp_d = cfg_exp_fifo_q;

  `AUTEUR_PIPE(cfg_exp_max_exp_pipe, PipeCfg.input_path.exponent_path.maximum_exponent, dotp_cfg_t, cfg_exp_max_exp_d, cfg_exp_max_exp_q, maximum_exponent_valid_d)

  `AUTEUR_PIPE(in_shifts_wrt_in_pipe, PipeCfg.input_path.exponent_path.maximum_exponent, logic [NrBlocks-1:0][NrMaxElementsPerBlock-1:0][MaxInWidth-1:0][InSuperFmtExpBits:0], in_shifts_wrt_in_d, in_shifts_wrt_in_q, maximum_exponent_valid_d)
  `AUTEUR_PIPE(absolute_max_exp_pipe, PipeCfg.input_path.exponent_path.maximum_exponent, logic [OutSuperFmtExpBits+1:0]                                                      , absolute_max_exp_d, absolute_max_exp_q, maximum_exponent_valid_d)
  `AUTEUR_PIPE(scale_shift_adj_pipe , PipeCfg.input_path.exponent_path.maximum_exponent, logic [NrBlocks-1:0][OutSuperFmtExpBits-1:0]                                        , scale_shift_adj_d , scale_shift_adj_q , maximum_exponent_valid_d)
  `AUTEUR_PIPE_VALID(in_scale_prod_exp_norm_valid, PipeCfg.input_path.exponent_path.maximum_exponent, maximum_exponent_valid_d, maximum_exponent_valid_q)

  logic [OutSuperFmtExpBits-1:0] y_exp_q;
  if (SyncWithFifos) begin
    `AUTEUR_FIFO(y_fifo_max_exp, get_max_exp_delay(PipeCfg)-YDelay, logic [OutSuperFmtExpBits-1:0], y_i.exponent, y_exp_q, y_valid_i, maximum_exponent_valid_q)
  end else begin
    `AUTEUR_PIPE(y_fifo_max_exp, get_max_exp_delay(PipeCfg)-YDelay, logic [OutSuperFmtExpBits-1:0], y_i.exponent, y_exp_q, y_valid_i)
  end

  logic [OutSuperFmtExpBits+1:0] max_exp_final_shifts_d, max_exp_final_shifts_q;

  logic [OutSuperFmtExpBits-1:0] y_shift_wide;
  logic [OutSuperFmtExpBits-1:0] in_shift_wide;

  logic [ShiftAmountWidth-1:0]   y_shift_d, y_shift_q;
  logic [ShiftAmountWidth-1:0]   in_shift;

  assign max_exp_final_shifts_d = absolute_max_exp_q;

  assign y_shift_wide           = max_exp_final_shifts_d >  y_exp_q ? max_exp_final_shifts_d - y_exp_q : 0;

  assign in_shift_wide          = max_exp_final_shifts_d <= y_exp_q ? y_exp_q - max_exp_final_shifts_d : 0;
  assign in_shift               = (in_shift_wide >> ShiftAmountWidth) != 0 ? '1 : in_shift_wide[ShiftAmountWidth-1:0];

  assign y_shift_d              = (y_shift_wide  >> ShiftAmountWidth) != 0 ? '1 : y_shift_wide[ShiftAmountWidth-1:0];


  typedef int unsigned fmt_start_t [NrJoinStages:0][MaxInWidth-1:0];

  function automatic fmt_start_t gen_fmt_start_table();
    fmt_start_t res = '{default: '0};

    for (int unsigned s = 0; s <= NrJoinStages; s++) begin
      for (int unsigned e = 0; e < MaxInWidth; e++) begin
        res[s][e] = e / get_max_width(NrJoinsPerStage, s) * LeadingBitPositions[s];
      end
    end

    return res;
  endfunction

  localparam int unsigned FmtStartTable [NrJoinStages:0][MaxInWidth-1:0] = gen_fmt_start_table();

  logic [NrIn-1:0][ShiftAmountWidth-1:0] in_shifts_norm;

  for (genvar i = 0; i < NrIn; i++) begin : normalize_input_shifts
    localparam int unsigned CurrentBlock = i / BlockSize;
    localparam int unsigned BlockBoundaryLow = BlockSize * CurrentBlock;
    localparam int unsigned BlockBoundaryLowAligned = BlockBoundaryLow / MaxInWidth * MaxInWidth;
    localparam int unsigned BlockSegment = (i - BlockBoundaryLowAligned) / MaxInWidth;

    logic [MaxInWidth*InSuperFmtExpBits:0] shift_wide;
    logic                                  overflow;

    always_comb begin : assign_wide_shifts
      shift_wide = '0;

      // Here we get rid of all the surplus carry bits if joining inputs
      for (int unsigned e = 0; e < MaxInWidth; e++) begin
        // Another nonconstant bound
        if (e >= LeadingBitPositions[cfg_exp_max_exp_q.num_joins]) begin
          break;
        end

        shift_wide[e*InSuperFmtExpBits+:InSuperFmtExpBits+1] = in_shifts_wrt_in_q[CurrentBlock][BlockSegment][e+FmtStartTable[cfg_exp_max_exp_q.num_joins][i%MaxInWidth]];
      end
    end

    assign overflow          = (shift_wide>>ShiftAmountWidth) != 0;
    assign in_shifts_norm[i] = overflow ? '1 : shift_wide[ShiftAmountWidth-1:0];
  end

  // Function to generate the shift adjustment table.
  // With formats that require 1+ joins, the final shifts of the mantissa sections have to be adjusted depending on which part of the larger mantissa they represent.
  // For example, suppose that each mantissa section has length 10 and we have a format that requires one join, the shift adjustment for the section with index 1
  // (the most significant one) is 0, while section 0 has to be shifted by 10 additional bits.
  typedef int unsigned adj_table_t [NrJoinStages:0][MaxInWidth-1:0];

  function automatic adj_table_t gen_adj_table();
    int unsigned res [NrJoinStages:0][MaxInWidth-1:0] = '{default: '0};

    for (int unsigned s = 0; s <= NrJoinStages; s++) begin
      for (int unsigned i = 0; i < MaxInWidth; i++) begin
        res[s][i] = (MaxInWidth-i-1) % get_max_width(NrJoinsPerStage, s);
      end
    end

    return res;
  endfunction

  localparam int unsigned AdjTable [NrJoinStages:0][MaxInWidth-1:0] = gen_adj_table();

  logic [NrIn-1:0][ShiftAmountWidth-1:0] in_shifts_final_d, in_shifts_final_q;
  logic                                  in_shifts_final_valid_d, in_shifts_final_valid_q;

  for (genvar i = 0; i < NrIn; i++) begin : assign_final_input_shifts
    logic [OutSuperFmtExpBits+1-ShiftAmountWidth:0] overflow;
    logic                                           overflow_adj;
    logic [ShiftAmountWidth-1:0]                    local_shift;
    logic [ShiftAmountWidth-1:0]                    local_shift_adj;

    // TODO: Check if overflow is optimizable
    assign {overflow,local_shift}          = in_shift + in_shifts_norm[i] + scale_shift_adj_q[i/BlockSize];
    assign {overflow_adj, local_shift_adj} = local_shift + AdjTable[cfg_exp_max_exp_q.num_joins][i%MaxInWidth] * ((InSuperFmtManBits+InManUnnorm) * 2); // Adjust the local shift if it is part of a larger mantissa
    assign in_shifts_final_d[i]            = |overflow || overflow_adj ? '1 : local_shift_adj;
  end

  assign in_shifts_final_valid_d = maximum_exponent_valid_q;

  `AUTEUR_PIPE(y_shift_pipe             , PipeCfg.input_path.exponent_path.final_shifts, logic [ShiftAmountWidth-1:0]          , y_shift_d             , y_shift_q             , in_shifts_final_valid_d)
  `AUTEUR_PIPE(max_exp_final_shifts_pipe, PipeCfg.input_path.exponent_path.final_shifts, logic [OutSuperFmtExpBits+1:0]        , max_exp_final_shifts_d, max_exp_final_shifts_q, in_shifts_final_valid_d)
  `AUTEUR_PIPE(in_shifts_final_pipe     , PipeCfg.input_path.exponent_path.final_shifts, logic [NrIn-1:0][ShiftAmountWidth-1:0], in_shifts_final_d     , in_shifts_final_q     , in_shifts_final_valid_d)
  `AUTEUR_PIPE_VALID(final_shift_pipe_valid, PipeCfg.input_path.exponent_path.final_shifts, in_shifts_final_valid_d, in_shifts_final_valid_q)  // Do we need this? We should be synchronized with the mantissa path at this point...


  logic [NrIn-1:0][2*InSuperFmtManBits+2*ScaleSuperFmtManBits+3:0] scale_in_prod_mant_d, scale_in_prod_mant_q;
  logic [NrIn-1:0]                                                 scale_in_prod_sign_d, scale_in_prod_sign_q;

  logic                                                            scale_in_prod_valid_d, scale_in_prod_valid_q;

  for (genvar i = 0; i < NrIn; i++) begin : gen_scale_input_products
    assign scale_in_prod_mant_d[i] = {in_prod_mant_carry[i],in_prod_mant_no_carry[i]}*scale_prod_mant_q[i/BlockSize];
    assign scale_in_prod_sign_d[i] = in_prod_sign[i] ^ scale_prod_sign_q[i/BlockSize];
  end

  assign scale_in_prod_valid_d = prod_mant_valid_q;

  `AUTEUR_PIPE(scale_in_prod_mant_pipe, PipeCfg.input_path.mantissa_path.scale_input_products, logic [NrIn-1:0][2*InSuperFmtManBits+2*ScaleSuperFmtManBits+3:0], scale_in_prod_mant_d, scale_in_prod_mant_q, scale_in_prod_valid_d)
  `AUTEUR_PIPE(scale_in_prod_sign_pipe, PipeCfg.input_path.mantissa_path.scale_input_products, logic [NrIn-1:0]                                                , scale_in_prod_sign_d, scale_in_prod_sign_q, scale_in_prod_valid_d)
  `AUTEUR_PIPE_VALID(scale_in_prod_valid_pipe, PipeCfg.input_path.mantissa_path.scale_input_products, scale_in_prod_valid_d, scale_in_prod_valid_q)


  // Y Input FIFO (Accumulation)

  logic                          y_sign_acc_q;
  logic [OutSuperFmtExpBits-1:0] y_exp_acc_q;
  logic [OutSuperFmtManBits-1:0] y_mant_acc_q;

  fp_flags_t y_flags_q;

  if (SyncWithFifos) begin
    `AUTEUR_FIFO(y_sign_fifo_acc, get_input_mant_delay(PipeCfg)-YDelay                    , logic                         , y_i.sign    , y_sign_acc_q, y_valid_i               , scale_in_prod_valid_q)
    `AUTEUR_FIFO(y_exp_fifo_acc , get_input_mant_delay(PipeCfg)-get_max_exp_delay(PipeCfg), logic [OutSuperFmtExpBits-1:0], y_exp_q     , y_exp_acc_q , maximum_exponent_valid_q, scale_in_prod_valid_q)
    `AUTEUR_FIFO(y_mant_fifo_acc, get_input_mant_delay(PipeCfg)-YDelay                    , logic [OutSuperFmtManBits-1:0], y_i.mantissa, y_mant_acc_q, y_valid_i               , scale_in_prod_valid_q)
    `AUTEUR_FIFO(y_flags_fifo   , get_input_mant_delay(PipeCfg)-YDelay                    , fp_flags_t                    , y_flags_i   , y_flags_q   , y_valid_i               , scale_in_prod_valid_q)
  end else begin
    `AUTEUR_PIPE(y_sign_fifo_acc, get_input_mant_delay(PipeCfg)-YDelay                    , logic                         , y_i.sign    , y_sign_acc_q, y_valid_i               )
    `AUTEUR_PIPE(y_exp_fifo_acc , get_input_mant_delay(PipeCfg)-get_max_exp_delay(PipeCfg), logic [OutSuperFmtExpBits-1:0], y_exp_q     , y_exp_acc_q , maximum_exponent_valid_q)
    `AUTEUR_PIPE(y_mant_fifo_acc, get_input_mant_delay(PipeCfg)-YDelay                    , logic [OutSuperFmtManBits-1:0], y_i.mantissa, y_mant_acc_q, y_valid_i               )
    `AUTEUR_PIPE(y_flags_fifo   , get_input_mant_delay(PipeCfg)-YDelay                    , fp_flags_t                    , y_flags_i   , y_flags_q   , y_valid_i               )
  end

  // Final Accumulation

  logic signed [MantAccWidth-1:0]               mant_acc_d, mant_acc_q;
  logic [OutSuperFmtExpBits+1:0]                exp_acc_d, exp_acc_q;
  logic                                         acc_valid_d, acc_valid_q;

  logic signed [NrIn-1:0][MantAccFracWidth+4:0] scale_in_prod_mant_signed;

  typedef logic [OutSuperFmtManBits+1:0]                         y_mant_signed_t;
  typedef logic [2*InSuperFmtManBits+2*ScaleSuperFmtManBits+3:0] scale_in_prod_mant_t;

  for (genvar i = 0; i < NrIn; i++) begin : assign_scale_in_prod_mant_signed
    // We add the +1 in the negative value calculation after truncation to even out the bias
    assign scale_in_prod_mant_signed[i] = signed'({scale_in_prod_sign_q[i] ? {1'b1,~scale_in_prod_mant_q[i]} : {1'b0,scale_in_prod_mant_q[i]}, {(MantAccFracWidth-2*InSuperFmtManBits-2*ScaleSuperFmtManBits){scale_in_prod_sign_q[i]}}}) >>> in_shifts_final_q[i];
  end

  always_comb begin : sum_mantissae
   mant_acc_d = signed'({y_sign_acc_q ? {1'b1,y_flags_q.is_denormal,~y_mant_acc_q}+1'b1 : {1'b0,~y_flags_q.is_denormal,y_mant_acc_q},{(AccExtraBits){1'b0}}}) >>> y_shift_q;

   for (int unsigned i = 0; i < NrIn; i++) begin
     mant_acc_d                   += signed'(scale_in_prod_mant_signed[i]);
     mant_acc_d                   += scale_in_prod_sign_q[i];
   end
  end

  assign exp_acc_d = max_exp_final_shifts_q >= y_exp_acc_q ? max_exp_final_shifts_q : y_exp_acc_q;

  assign acc_valid_d = scale_in_prod_valid_q;

  `AUTEUR_PIPE(mant_acc_pipe, PipeCfg.accumulation, logic [MantAccWidth-1:0]      , mant_acc_d, mant_acc_q, acc_valid_d)
  `AUTEUR_PIPE(exp_acc_pipe , PipeCfg.accumulation, logic [OutSuperFmtExpBits+1:0], exp_acc_d , exp_acc_q , acc_valid_d)
  `AUTEUR_PIPE_VALID(acc_valid_pipe, PipeCfg.accumulation, acc_valid_d, acc_valid_q)


  // Final exception handling

  logic res_is_infinity_d, res_is_nan_d, res_is_infinity_q, res_is_nan_q;

  logic [NrBlocks-1:0] positive_infinity_mask, negative_infinity_mask;

  always_comb begin : final_exception_detector
    res_is_infinity_d = 1'b0;
    res_is_nan_d      = 1'b0;

    positive_infinity_mask = '0;
    negative_infinity_mask = '0;

    res_is_nan_d      |= y_flags_q.is_nan | (|in_is_nan_q) | (|scale_is_nan_q);
    // We have a infinity times zero product between inputs and scales
    res_is_nan_d      |= in_prod_any_zero_q & scale_is_infinity_q;
    // We have a infinity times zero product between scales and inputs
    res_is_nan_d      |= scale_prod_any_zero_q & in_is_infinity_q;

    positive_infinity_mask = (scale_prod_any_negative_infinity_q & in_prod_any_negative_infinity_q) | in_prod_any_positive_infinity_q | scale_prod_any_positive_infinity_q;
    negative_infinity_mask = (scale_prod_any_negative_infinity_q ^ in_prod_any_negative_infinity_q);

    // One scale-input product is a positive infinite and another is a negative infinite
    res_is_nan_d      |= |positive_infinity_mask && |negative_infinity_mask;
    // The bias is infinite and the result of a product is an infinite of the opposite sign
    res_is_nan_d      |= y_sign_acc_q ? y_flags_q.is_infinity && |positive_infinity_mask : y_flags_q.is_infinity && |negative_infinity_mask;

    if (~res_is_nan_d) begin
      res_is_infinity_d |= y_flags_q.is_infinity | (|in_is_infinity_q) | (|scale_is_infinity_q);
    end
  end

  `AUTEUR_PIPE(res_is_infinity_d, PipeCfg.accumulation, logic, res_is_infinity_d, res_is_infinity_q, acc_valid_d)
  `AUTEUR_PIPE(res_is_nan_d     , PipeCfg.accumulation, logic, res_is_nan_d     , res_is_nan_q, acc_valid_d     )


  // Normalization and Rounding

  logic                              final_sign_d, final_sign_q;
  logic [OutSuperFmtExpBits-1:0]     final_exp_d, final_exp_q;
  logic [OutSuperFmtManBits-1:0]     final_mant_d, final_mant_q;
  logic                              norm_valid_d, norm_valid_q;

  logic [MantAccWidth-2:0]           mant_acc_unsigned;
  logic [$clog2(MantAccWidth-1)-1:0] mant_acc_lz;
  logic                              mant_acc_is_zero;

  logic [MantAccWidth:0]             final_mant_pre_round;

  logic [OutSuperFmtExpBits-1:0]     final_exp_pre_overflow;
  logic [1:0]                        final_exp_overflow;
  logic                              final_exp_positive_overflow, final_exp_negative_overflow;
  logic                              res_is_denormal;

  fp_flags_t                         final_flags_d, final_flags_q;

  assign mant_acc_unsigned = mant_acc_q[MantAccWidth-1] ? ~mant_acc_q + 1 : mant_acc_q;

  lzc #(
    .WIDTH (MantAccWidth-1),
    .MODE  (1)
  ) acc_leading_zeros_counter (
    .in_i    (mant_acc_unsigned),
    .cnt_o   (mant_acc_lz),
    .empty_o (mant_acc_is_zero)
  );

  // Here, 2 bits are not theoretically sufficient to identify every possible overflow, however, the ones we cannot identify cannot happen in practice, since MX only applies to formats with 5 or less exponent bits
  assign {final_exp_overflow,final_exp_pre_overflow} = mant_acc_lz < MantAccIntWidth ? exp_acc_q + (MantAccIntWidth - 1 - mant_acc_lz) : exp_acc_q - (mant_acc_lz - MantAccIntWidth + 1);
  assign final_exp_d                                 = ((final_exp_positive_overflow | final_exp_negative_overflow)) ? '0 : final_exp_pre_overflow;

  assign final_exp_positive_overflow = ~final_exp_overflow[1] & final_exp_overflow[0];
  assign final_exp_negative_overflow = final_exp_overflow[1];

  // A result is denormal if the mantissa requires a left shift to be normalized but the required shift amount is either negative or zero
  assign res_is_denormal = final_exp_negative_overflow || final_exp_pre_overflow == '0;

  // If the result is denormal we need to shift the mantissa by the pre-normalization exponent
  assign final_mant_pre_round = res_is_denormal ? (exp_acc_q[OutSuperFmtExpBits+1] ? mant_acc_unsigned >> ~exp_acc_q[$clog2(MantAccWidth-1)-1:0] + 2'd2 : mant_acc_unsigned << (exp_acc_q[$clog2(MantAccWidth-1)-1:0] - 1)) : (mant_acc_lz < MantAccIntWidth ? mant_acc_unsigned >> (MantAccIntWidth - 1 - mant_acc_lz) : mant_acc_unsigned << (mant_acc_lz - MantAccIntWidth + 1));
  assign final_mant_d         = final_mant_pre_round[OutSuperFmtManBits+AccExtraBits-1:AccExtraBits];

  assign final_sign_d         = mant_acc_q[MantAccWidth-1];

  assign norm_valid_d         = acc_valid_q;

  assign final_flags_d.is_zero     = mant_acc_is_zero & ~res_is_nan_q;
  assign final_flags_d.is_denormal = res_is_denormal;
  assign final_flags_d.is_infinity = ~final_flags_d.is_zero & ~res_is_nan_q & (res_is_infinity_q | final_exp_positive_overflow);
  assign final_flags_d.is_nan      = res_is_nan_q;

  `AUTEUR_PIPE(final_sign_pipe , PipeCfg.normalization, logic                         , final_sign_d , final_sign_q , norm_valid_d)
  `AUTEUR_PIPE(final_exp_pipe  , PipeCfg.normalization, logic [OutSuperFmtExpBits-1:0], final_exp_d  , final_exp_q  , norm_valid_d)
  `AUTEUR_PIPE(final_mant_pipe , PipeCfg.normalization, logic [OutSuperFmtManBits-1:0], final_mant_d , final_mant_q , norm_valid_d)
  `AUTEUR_PIPE(final_flags_pipe, PipeCfg.normalization, fp_flags_t                    , final_flags_d, final_flags_q, norm_valid_d)
  `AUTEUR_PIPE_VALID(norm_valid_pipe, PipeCfg.normalization, norm_valid_d, norm_valid_q)

  assign z_o.sign     = final_sign_q;
  assign z_o.exponent = final_exp_q;
  assign z_o.mantissa = final_mant_q;
  assign z_flags_o    = final_flags_q;

  assign out_valid_o  = norm_valid_q;

endmodule
