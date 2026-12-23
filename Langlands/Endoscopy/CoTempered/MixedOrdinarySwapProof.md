# Proof of the ordinary Aubert swap for mixed Arthur rows

This module proves `Langlands.Endoscopy.CoTempered.mixedOrdinarySwap`, of type
`MixedOrdinarySwapStatement.{u,t,l}` (module `MixedOrdinarySwap`). Let `X` be a
family of A-parameters of the Weil group of `E` in which every member except
`X k` is tempered and `X k` has `MixedOperators.Shape`, with all dimensions
positive. Let `c` be a full correspondence for `GL` over `E`, and let `src` and
`tgt` be Arthur rows of `X` and of the swapped family `fun j => swapRep (X j)`.
The theorem says `src.OrdinarySwap tgt`: the alternating Aubert operator
`Aubert.alternatingOperator` of `GL_N(E)`, `N = ∑ j, d j`, sends the class of
`src.rep` to the class of `tgt.rep` or to its negative.

This is the step of AGIKMS, Proposition 4.5.2, saying that the Aubert
involution exchanges `π_ψ` and `π_ψ̂` on `GL_N(E)` up to sign.

## The proof

1. `MixedOperators.assemblyOfFull` writes the full correspondence `c` as an
   assembly `IsAssemblyOf _ c₀ c` of a supercuspidal correspondence `c₀`.
2. `MixedOperators.rowLabels_tadic` (module `MixedTadicLabels`) computes the
   summed labels. It gives unitary cuspidal data `ρ_i` and positive integers
   `A_i, B_i`, `i : Fin r`, with
   `∑ j, rowLabel c₀ (X j) = ∑ i, a(B_i, A_i)^(ρ_i)` and
   `∑ j, rowLabel c₀ (swapRep (X j)) = ∑ i, a(A_i, B_i)^(ρ_i)`, where
   `a(n, d)^ρ` is `tadicMultisegment ρ n d`.
3. `MixedOperators.ArthurRow.ordinarySwap_of_rowLabels` finishes the proof:
   - `HasParameter.rowLabelHead` (module `MixedArtinLabel`), applied to
     `src.parameter` and `tgt.parameter`, makes `src.rep` a Langlands head of
     `∑ j, rowLabel c₀ (X j)` and `tgt.rep` a Langlands head of
     `∑ j, rowLabel c₀ (swapRep (X j))`. Rewriting with the two equalities of
     step 2 gives heads of `∑ i, a(B_i, A_i)^(ρ_i)` and
     `∑ i, a(A_i, B_i)^(ρ_i)`.
   - `Classification.UnitarySpehProduct.alternatingOperator_tadicSum` (module
     `UnitarySpehProductDual`), applied with the p-adic field
     `E.asPadicField`, its topological data `fieldData F E` and `N > 0` from
     `src.pos`, shows that the alternating operator sends the class of the
     first head to plus or minus the class of the second. This is the
     disjunction `z = y ∨ z = -y` that defines `OrdinarySwap`, with the
     finite-length proofs `src.finite` and `tgt.finite`.

The step 3 lemma takes the label equalities as hypotheses, so it depends only
on the Arthur rows and on the parameter-side computation through those two
equations.

## Dependencies

- `Langlands.Endoscopy.CoTempered.MixedTadicLabels`: the label computation
  `rowLabels_tadic`.
- `Langlands.Representation.Classification.UnitarySpehProductDual`: the Aubert
  duals of irreducible products of unitary Speh representations,
  `alternatingOperator_tadicSum`.
- `MixedBlockLabel` (`assemblyOfFull`) and `MixedArtinLabel`
  (`HasParameter.rowLabelHead`).
