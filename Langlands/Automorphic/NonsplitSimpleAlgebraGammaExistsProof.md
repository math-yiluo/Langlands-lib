# Godement–Jacquet gamma factors for non-split central simple algebras

Module `Langlands.Automorphic.NonsplitSimpleAlgebraGammaExistsProof`, namespace
`Langlands.Automorphic.DivisionHeckeClass`. The theorem `nonsplitSimpleAlgebraGammaExists`
proves `NonsplitSimpleAlgebraGammaExistsStatement`. Let `F` be a finite extension of `ℚ_p` and
`B` a central simple `F`-algebra of dimension `n²` with no `F`-algebra isomorphism to `M_n(F)`.
For every irreducible admissible representation of `Bˣ` and every nontrivial unitary additive
character of `F`, the theorem gives an additive Haar measure on `B` and a nonzero rational
gamma factor in the variable `q^(-s)`. This factor satisfies the functional equation
`IsSimpleGammaFactor` for the zero extensions of the representation's smooth coefficients.

## The proof

The Lean proof is one application of
`Langlands.GodementJacquet.SimpleAlgebra.Reduction.nonsplitSimpleAlgebraGammaReduction`
(module `Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitSimpleAlgebraGammaReductionProof`).
That theorem proves `NonsplitSimpleAlgebraGammaReductionStatement`: the target statement
follows from three premises. The proof supplies the three theorems of the namespace
`Langlands.GodementJacquet.SimpleAlgebra` that prove them.

* `nonsplitAbsolutelyCuspidalZetaData` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.NonsplitAbsolutelyCuspidalZetaDataProof`)
  proves `NonsplitAbsolutelyCuspidalZetaDataStatement`. Every absolutely cuspidal irreducible
  admissible representation of the units of a non-split central simple algebra satisfies
  `HasSimpleZetaData`. This predicate gives one Haar measure and one nonzero rational `γ`.
  For each test function and coefficient, it also gives convergent rational continuations
  satisfying the functional equation with `γ`. Godement–Jacquet treat these representations in
  §4, for division algebras, and in §5, for the higher-rank case. The Lean proof
  treats both cases uniformly.
* `idempotentInductionZetaData` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentInductionZetaDataProof`)
  proves `IdempotentInductionZetaDataStatement`. Let `e ≠ 0, 1` be an idempotent of `B`, and
  let `σ'` and `σ''` be admissible representations of the unit groups of the corners `e B e`
  and `(1 − e) B (1 − e)`, respectively. Assume that both satisfy `HasSimpleZetaData` and
  that `Fˣ` acts by scalars on each. Then the normalized induced representation
  `idempotentInduced F he σ' σ''` also satisfies `HasSimpleZetaData`. The result and its proof
  are modelled on Theorem 3.4 of Godement–Jacquet and its proof. That theorem also assumes that
  the two inducing representations are admissible (printed p. 36).
* `idempotentParabolicSubrepresentation` (module
  `Langlands.Representation.GodementJacquet.SimpleAlgebra.IdempotentParabolicSubrepresentationProof`)
  proves `IdempotentParabolicSubrepresentationStatement`. Let `π` be an irreducible admissible
  representation whose Jacquet module along `U_e = 1 + e B (1 − e)` is nonzero. Then `π` embeds
  in the normalized induced representation from irreducible admissible representations of the
  two corner unit groups. This is Proposition 2.12 of Godement–Jacquet combined with their
  decomposition (2.8) of irreducible admissible representations of a product of two groups.

Inside the reduction, the module `NonsplitSimpleAlgebraGammaReductionProof` proves
`HasSimpleZetaData` by strong induction on the degree `n`. An absolutely cuspidal
representation is covered by the first premise. Otherwise its Jacquet module along some
`U_e` with `e ≠ 0, 1` is nonzero. The third premise then embeds it in the representation
induced from irreducible admissible representations `σ'`, `σ''` of the two corner unit groups.
Both corners are non-split central simple algebras of smaller degree. So the induction
hypothesis gives zeta data for `σ'` and `σ''`. By Schur's lemma for irreducible admissible
representations, the scalars of `F` act on them by scalars. The second premise, applied with
the admissibility of `σ'` and `σ''`, then gives zeta data for the induced representation. The smooth coefficients of `π` lie in the coefficient span of the
induced representation, so `π` inherits the same Haar measure and gamma factor. Finally,
`1 < q` gives uniqueness of rational continuation. So the functional equation holds for every
pair of continuations allowed by `IsSimpleGammaFactor`, not only for the pair supplied by the
zeta data.

## Comparison with Godement–Jacquet

On printed pp. 46–47, Godement–Jacquet reduce Theorem 3.3 to the absolutely cuspidal case. By
Theorem 2.14 an irreducible admissible representation is a component of a representation
induced from absolutely cuspidal representations of the Levi factor of some parabolic subgroup.
Proposition 3.5 passes the assertions of Theorem 3.3 to such induced representations, and
Corollary 3.6 passes them to the components. The Lean proof uses only the maximal parabolic
subgroups `P_e`. It iterates them by induction on the degree and applies the maximal-parabolic
form of Theorem 3.4 at each step.

## Source

R. Godement and H. Jacquet, *Zeta Functions of Simple Algebras*, Lecture Notes in Mathematics
260, Springer, 1972. Retained source `godement-jacquet-1972-zeta-simple-algebras`, SHA-256
`86a8900900504adeb5757a04b5bb8a8754e6ef00b0fff49754096d371f59d568` (printed page = PDF
page − 10). (2.8), printed p. 10. Proposition 2.12, printed pp. 25–26. Theorem 2.14, printed
p. 26. Theorem 3.3, printed pp. 30–31. Theorem 3.4 and its proof, printed pp. 36–45.
Proposition 3.5, Corollary 3.6 and the reduction to absolutely cuspidal representations,
printed pp. 46–47. The absolutely cuspidal case, §§4–5, printed pp. 48–72.
