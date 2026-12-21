# Factor inputs of the mixed split from the ordinary Aubert image

Source: H. Atobe, W. T. Gan, A. Ichino, T. Kaletha, A. Mínguez, S. W. Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504. In the proof of Proposition 4.5.2 the twisted Aubert dual of the
representation `π_ψ` of `GL_N(E)` is `±π_ψ̂` in the Grothendieck group. The sign `β`
of that identity is the scalar compared in Lemma 4.4.4 and Corollary 4.5.3.

## Provenance

The module is derived. It combines three results:

* the statement `MixedOrdinarySwapStatement` of the identity `D(π_ψ) = ±π_ψ̂` for the
  Arthur rows of Proposition 4.5.2, from
  `Langlands.Endoscopy.CoTempered.MixedOrdinarySwap`;
* `MixedOperators.ArthurRow.exists_terminalSign` from the same module. Assuming that
  statement, it gives a nonzero terminal sign of the actual Aubert complex of the source
  row on the swapped row;
* the structure `MixedSplitInput.FactorInput` from
  `Langlands.Endoscopy.CoTempered.MixedSplitInput`, whose fields `β` and `terminal`
  are such a terminal sign.

So the module turns the field `terminal` of a `FactorInput` into a consequence of
`MixedOrdinarySwapStatement`. The remaining fields are inputs.

## Declarations

All declarations are in the namespace
`Langlands.Endoscopy.CoTempered.MixedSplitInput.FactorInput`. Throughout, `h` is a
proof of `MixedOrdinarySwapStatement`. The family `X` of A-parameters of `W_E` has a
distinguished index `k` with:

* the blocks `X j` for `j ≠ k` tempered (`htemp`);
* `X k` of the shape `φ₀ ⊠ S₂` of `MixedOperators.Shape` (`hshape`);
* all block dimensions positive (`hd`).

The map `c` is a full correspondence (`hfull`) and `σ` is continuous (`hc`). Finally,
`src` and `tgt` are `MixedOperators.ArthurRow`s for `X` and for
`fun j => swapRep (X j)`.

* `ordinaryBeta h k htemp hshape hd hfull hc src tgt : ℂ` is a terminal sign chosen
  from `MixedOperators.ArthurRow.exists_terminalSign`.
* `ordinaryBeta_ne_zero`: `ordinaryBeta h k htemp hshape hd hfull hc src tgt ≠ 0`.
* `ordinaryBeta_terminal`: `ordinaryBeta h k htemp hshape hd hfull hc src tgt` is a
  terminal sign, `MixedOperators.TerminalSign`, of
  `MixedOperators.sourceComplex σ hσ hc src.rep src.finite src.action src.twists` on
  `tgt.rep` with the action `tgt.action`.
* `ofOrdinary h k htemp hshape hd hfull src tgt degree srcRow tgtRow signed ecr1
  nonvanishing : FactorInput σ hσ hc ψW c X D ea eb F₀`. It is the factor input with
  the given rows, degree identity, signed identity, ECR1 and nonvanishing, and with
  sign `β := ordinaryBeta h k htemp hshape hd hfull hc src tgt`. So its `β` is nonzero
  by `ordinaryBeta_ne_zero`, and its field `terminal` is `ordinaryBeta_terminal`.

## Use

For a factor input built by `ofOrdinary`, `FactorInput.beta_eq` from
`Langlands.Endoscopy.CoTempered.MixedSplitInput` identifies the packet sign `F₀.beta`
with `ordinaryBeta`. Building the two factor inputs of `FactorInput.normalizations`
with `ofOrdinary` removes their terminal-sign premises. They are replaced by the single
hypothesis `MixedOrdinarySwapStatement`.
