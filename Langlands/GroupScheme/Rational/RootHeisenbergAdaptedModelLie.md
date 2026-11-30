# The Lie lattice of an adapted integral model of a multipliable root group

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelLie`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Take adapted chart data `D` for a Heisenberg normal form `N` of a multipliable root group `U`
(module `RootHeisenbergAdaptedModel`). This module computes the Lie lattice of the integral
model `D.model` (`IntegralModel.lieLattice`). A tangent vector `Y` of `U_K`, as a point over the
dual numbers `K[ε]`, lies in it exactly when its chart coordinates are `(ε B_V a, ε B_W b)` with
`a ∈ Rᵈ`, `b ∈ Rᵐ`. The quadratic correction `q` of the coordinate change does not contribute
to first order, because `ε² = 0`. Compare Kaletha–Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), §C.4.5, p. 702. There the differential of the coordinate change (C.4.1) is the
identity, so the Lie algebra of the model of the unitary group is the product of the Lie
algebras of the two lattice factors. §C.5.4 (pp. 705–706) states the resulting Lie algebras of
the models of multipliable root groups. The formulation is internal to the Library.

## Dual numbers

- `dualTest A`: the test scheme `Spec A[ε]` over `Spec A`. `dualSections A : A[ε] →+* Γ(Spec A[ε])`
  and `epsSection A z`, the section `ε z`.
- `testRingHom_dualTest`, `testRingHom_dualTest_mul_epsSection`, `epsSection_mul_epsSection`
  (`ε z · ε w = 0`), `epsSection_add`, `epsSection_zero`, `epsSection_sum`: arithmetic of these
  sections.
- `matrixVec_testRingHom_epsSection`, `quad_testRingHom_epsSection`: `matrixVec` of `ε z` is
  `ε` times `matrixVec` of `z`, and `quad` of `ε z` vanishes.

## First-order points

- `AdaptedChart.quadEquiv_epsSection`: the coordinate change sends `(ε x, ε w)` to
  `(ε B_V x, ε B_W w)`.
- `AdaptedChart.vec_pointsEquiv_affineBaseChangeEquiv`,
  `AdaptedChart.center_pointsEquiv_affineBaseChangeEquiv`: coordinates of the affine base change
  of a point of the generic fibre.
- `AdaptedChart.epsPoint a b`: the point of `D.group` over `R[ε]` with coordinates `(ε a, ε b)`.
  `dualTestOver` is `Spec K[ε]` over `Spec R`. `vec_pointsEquiv_affineMap_epsPoint` and
  `center_pointsEquiv_affineMap_epsPoint` give its coordinates over `K[ε]`.
- `AdaptedChart.vec_pointsEquiv_affineMap`, `AdaptedChart.center_pointsEquiv_affineMap`:
  coordinates of points of `D.group` are natural in the coefficient algebra.

## The Lie lattice

Assume `U` is affine over `Spec k`.

- `AdaptedChart.genericIso_inv_hom`: the generic isomorphism composed with its inverse.
- `AdaptedChart.mem_lieLattice_of_basePointsEquiv_eq`: if the chart coordinates of `Y` over
  `K[ε]` are `(ε B_V a, ε B_W b)`, then `Y ∈ Lie(D.model)`. By `basePointsEquiv_genericIso` and
  `quadEquiv_epsSection`, the point of the generic fibre of `D.group` corresponding to `Y` has
  coordinates `(ε a, ε b)`. So it is the image of `epsPoint a b`, which reduces to `1` modulo `ε`.
- `AdaptedChart.exists_basePointsEquiv_eq_of_mem_lieLattice`: conversely, a tangent vector in the
  image of `Lie(D.model)` comes from an `R[ε]`-point reducing to `1`. Its coordinates are
  `(ε a, ε b)` with `a`, `b` integral, and the coordinate change maps them to
  `(ε B_V a, ε B_W b)`.
- `AdaptedChart.mem_lieLattice_iff`: the two directions together.
