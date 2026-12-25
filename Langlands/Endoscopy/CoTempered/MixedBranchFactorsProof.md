# Proof of the factor inputs of the marked comparison

Module `Langlands.Endoscopy.CoTempered.MixedBranchFactorsProof`.

This module proves `MixedBranchFactorsStatement` (module `MixedBranchFactors`) as the
theorem `mixedBranchFactors`. The statement derives, from
`MixedComparisonAssemblyStatement`, a comparison `T : MixedPairing.Comparison J y x`
together with `MixedBranch.Factors E T`, for the pair `(y, x)` of the final inductive
step (case (c)) of the proof of (⋆) in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §7.6.

## Declarations

- `mixedBranchFactors : MixedBranchFactorsStatement`.

## Proof

1. Apply the assumed `MixedComparisonAssemblyStatement` to the pair `(y, x)`, the
   identification `move`, the duality `irr` and the hypotheses of the assembly listed in
   the statement. This gives positive factor comparisons `pos s` with duality `pdual s`,
   sign `Jd.sign` and scalar `β s` for every `s`, the twist comparison when it is
   required, and the commutation clause `MixedComparison.Commutes` for `pos` together
   with the negative factors `(Nn s).factor`.
2. Let `T` be `MixedComparison.comparison` built from these data: the group equality
   `hG`, `move`, the determinant compatibility, `irr`, the sign `Jd.sign` with its square
   `1`, the twist comparison, `pos`, the negative factors `(Nn s).factor` and the
   commutation clause. Its fields `move`, `dual` and `neg` are these inputs by
   definition, so `T.move = move`, `T.dual = irr` and `HEq (T.neg s) (Nn s).factor` hold
   by `rfl`.
3. The structure `MixedBranch.Factors E T` is filled field by field.
   - The field normalizations (`parity`, `oldParity`, `glParity`, `σ`, `hσ`,
     `continuous`, `split`, `ψW`, `invariant`, `cor`, `full`) are the corresponding
     hypotheses.
   - `zero` is `PacketTable.Transfers.Negative.neg_zero` applied to `Nn 0`, since
     `T.neg 0` is `(Nn 0).factor` by definition.
   - `singleton` is `PacketTable.Transfers.Negative.neg_singleton` applied to `Nn` at the
     flip `move.symm (p.component p.flipAll)`, with the lift and the GL datum of
     `c.X.D.factors`, the block `b`, the identification `e` and the class hypothesis.
     The singleton hypothesis on the negative multiset is restated at
     `T.move (move.symm (p.component p.flipAll))`, which reduces to `hb` by
     `AddEquiv.apply_symm_apply`. The duality compatibility of `e` is written in
     `MixedBranchFactorsStatement` and in `neg_singleton` with two separate `match`
     expressions on the lift (dual basis without a lift, conjugate dual with one), which
     Lean does not identify syntactically. A case split on `c.X.D.factors.lift` reduces
     both to the same proposition, so the hypothesis of the statement serves.
   - `whole` and `plus` are the positive factor input hypotheses applied to `pos 0` and
     to `pos` at the flip, with the duality, sign and scalar equalities from step 1.
