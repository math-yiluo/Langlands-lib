# Proof of `ComplexRegularUnitaryPrincipalSeriesStatement`

Module: `Langlands.Representation.RealReductive.ComplexRegularUnitaryPrincipalSeriesProof`.

The theorem `Langlands.RealReductive.complexRegularUnitaryPrincipalSeries n` proves
`ComplexRegularUnitaryPrincipalSeriesStatement n`. It uses the axioms `propext`,
`Classical.choice` and `Quot.sound`.

## Proof

* `exists_tempered_model` (module `ComplexRegularUnitaryTempered`) gives characters `d` and a
  permutation `σ`, where each `d_a` has exponent `0` and weight `2λ_{σ a}`. It also gives a
  bijective intertwining map `A`.
* The characters `χ_i` of the statement have exponent `0` and weight
  `2 (-κ(n-1-i)) + n - 1 - 2i = 2λ_i`. So `d = χ ∘ σ` (`ComplexPermutation.eq_of_params`), and
  `List.ofFn χ` is a rearrangement of `List.ofFn d`.
* The standard module of `d` is tempered, hence irreducible
  (`complexTemperedStandardIrreducible`). The Library's `complexStandardPermutation` gives a
  bijective intertwining map `T` from the standard module of `χ` to that of `d`.
* `S = A ∘ T` is the required linear equivalence:
  * `kRep P k = P(g)` when `matrixOf g = k`;
  * `gkLie P (1 ⊗ X) = P.lie (X, X̄)` (`gkLie_tmul`).

## Sources

A. I. Badulescu and D. Renard, *Unitary dual of GL(n) at archimedean places and global
Jacquet–Langlands correspondence*, Compositio Math. 146 (2010), Theorem 7.2 and Proposition 9.1,
printed pp. 1130 and 1132, describe the representation. The proof here does not use that
classification. It uses the Langlands classification together with the Dirac inequality
(module `ComplexRegularUnitaryTempered`).
