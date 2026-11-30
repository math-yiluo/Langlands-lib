# Anisotropic outer forms of type `A_{2m+1}` over totally complex fields

Module: `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexOuterTypeAMiddleObstructionProof`.

This module proves `Langlands.GroupScheme.NumberFieldTotallyComplexOuterTypeAMiddleObstructionStatement`
(module `Langlands.GroupScheme.Rational.NumberFieldTotallyComplexOuterTypeAMiddleObstruction`)
in every universe. Let `K` be a totally complex number field and `H` an affine, locally
finite-type, simply connected, absolutely almost-simple group over `K` of outer type
`A_{2m+1}`, numbered by `CartanMatrix.A (2 * m + 1)`. If `H` is anisotropic, its Tits
obstruction at the star-fixed fundamental weight of the middle vertex is nonzero.

The proof is by contraposition. If the obstruction vanishes, then `H ≅ SU(B, τ)` for a
central simple algebra `B` of degree `2m + 2` over a quadratic extension `F/K` with a
unitary involution `τ` whose discriminant class vanishes. Then `B ≅ M_r(D)` with `r` even, and
by Landherr's theorem `τ` is hyperbolic. A hyperbolic idempotent of `B` gives a nontrivial
cocharacter of `SU(B, τ)`, so `H` is not anisotropic. This is the classical argument recorded
on the Markdown page of the statement. It follows Knus–Merkurjev–Rost–Tignol, *The Book of
Involutions*, and Platonov–Rapinchuk, *Algebraic Groups and Number Theory*, Theorem 6.27
(Landherr). In the Lean proof the hermitian forms of that argument are replaced by
idempotents of `B`.

## Statements

- `Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle.exists_hyperbolic_idempotent_of_chartDiscriminantClass_eq_zero`.
  Let `K` be a totally complex number field, `L/K` a finite Galois extension, `F ⊆ L` a
  quadratic extension of `K`, and `c : Cocycle F (Fin (2 * (m + 1)))` a unitary chart (module
  `Langlands.LinearAlgebra.UnitaryTwistedChart`), with algebra `c.Alg` and involution
  `c.involution`. If `c.chartDiscriminantClass = 0`, there are an idempotent `e` of `c.Alg`
  with `c.involution e = 1 - e` and a unit `P` with `P * e = (1 - e) * P`.
- `Langlands.LinearAlgebra.UnitaryTwistedChart.Cocycle.not_isAnisotropic_of_chartDiscriminantClass_eq_zero`.
  Under the same hypotheses the special unitary group scheme
  `UnitaryAlgebra.groupScheme F c.involution` is not `IsAnisotropic`.
- `Langlands.GroupScheme.OuterTypeAUnitaryAlgebra.MiddleUnitaryChart.not_isAnisotropic_of_eq_zero`.
  Over a totally complex number field `K`, let `C : MiddleUnitaryChart H m β` be a middle
  unitary chart of an affine group `H` over `K` (module
  `Langlands.GroupScheme.SimplyConnected.MiddleUnitaryChart`). If `β = 0`, then `H` is not
  `IsAnisotropic`.
- `Langlands.GroupScheme.numberFieldTotallyComplexOuterTypeAMiddleObstruction`: the target
  statement.

## Proofs

**Hyperbolic idempotent.** `c.Alg` is a finite-dimensional simple `F`-algebra, so by
Wedderburn's theorem (`IsSimpleRing.exists_algEquiv_matrix_divisionRing_finite`) there is an
`F`-algebra isomorphism `Φ : c.Alg ≃ M_r(D)` for a division `F`-algebra `D` and some `r > 0`.
`D` is central over `F` (`isCentral_of_algEquiv_matrix`). The vanishing of the chart
discriminant makes `r` even
(`Cocycle.even_matrixSize_of_chartDiscriminantClass_eq_zero`, module
`Langlands.Algebra.NumberFieldUnitaryDiscriminantDegree`). The involution acts on `F` by the
nontrivial automorphism `conjugation K F` (`c.involution_algebraMap`), which moves some
element of `F` (`conjugation_ne_one`). Thus `exists_hyperbolic_twist` (module
`Langlands.Algebra.CentralSimple.HyperbolicLandherr`) applies. It gives a unit `y` with
`τ y = y`, an idempotent `e₀` with `y⁻¹ τ(e₀) y = 1 - e₀`, and a unit `j` with
`j e₀ = (1 - e₀) j`. Then `exists_hyperbolic_idempotent` from the same module produces
`e` and `P`. That result applies Landherr's theorem `numberFieldLandherr`. Its norm hypothesis
at the nonsplit finite places `v` asks that for every split chart
`F_v(√d) ⊗_F c.Alg ≃ M_n(F_v(√d))` with Hermitian Gram matrix `H` of the involution and `n`
even, `(-1)^(n/2) det H` be a norm from `F_v(√d)`. This is
`exists_star_mul_eq_det_of_chartDiscriminantClass_eq_zero` (module
`Langlands.LinearAlgebra.UnitaryTwistedChartNonsplitNorm`), applied with
`F_v = v.adicCompletion K`, which has characteristic zero.

**Not anisotropic.** With `e` and `P` as above, `UnitaryAlgebra.not_isAnisotropic_of_idempotent`
(module `Langlands.GroupScheme.Examples.UnitaryAlgebraHyperbolicTorus`) shows that
`groupScheme F c.involution` is not anisotropic. A number field is infinite, as that result
requires.

**Charts.** Let `C` be a middle unitary chart of `H` with class `β = 0`. The field
`C.class_eq : β = C.cocycle.chartDiscriminantClass` gives
`C.cocycle.chartDiscriminantClass = 0`, and the first result gives `e` and `P` in the
algebra of `C.cocycle`. By `UnitaryAlgebra.exists_ne_zero_hom_gm` there is a nonzero
homomorphism `f : Gm ⟶ groupScheme C.F C.cocycle.involution`. If `H` were anisotropic, the
composite `f ≫ C.groupIso.hom : Gm ⟶ H` would be trivial
(`IsAnisotropic.hom_eq_zero_of_isSplitTorus` with `isSplitTorus_gm`). Then
`f = (f ≫ C.groupIso.hom) ≫ C.groupIso.inv` would be trivial too, a contradiction.

**Main theorem.** Let `H`, `d`, `m`, `e`, `hsc`, `w` and `hw` be as in the statement, and
suppose that `d.pinning.titsObstruction hsc w = 0`. The given Galois element moving a vertex
shows that `d.StarIsTrivial` fails. So
`OuterTypeAUnitaryAlgebra.exists_middleUnitaryChart` gives a chart
`C : MiddleUnitaryChart H m (d.pinning.titsObstruction hsc w)`. Its class is zero, so
`C.not_isAnisotropic_of_eq_zero` contradicts the anisotropy of `H`.
