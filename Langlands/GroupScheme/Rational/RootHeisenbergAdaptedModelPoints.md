# The integral points of an adapted integral model of a multipliable root group

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModelPoints`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Take the setting of the module `RootHeisenbergAdaptedModel`: a Heisenberg normal form `N` of
a multipliable root group `U` over `k`, natural vector coordinates `e`, `e'` in which the
cocycle is bilinear, a domain `R` with fraction field `K ⊇ k`, and adapted chart data `D`. This
module computes the integral points of the model `D.model` in chart coordinates. A rational
point of `U_K` is integral exactly when its chart coordinates are `(B_V a, B_W b + q(a))` for
integral vectors `a`, `b`. Compare the integral points of the models of the unitary group in
Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023), Lemma C.4.2 and Corollary C.4.3
(pp. 700–701), which in the coordinates (C.4.1)–(C.4.2) form a product of lattices. The
formulation is internal to the Library.

## Auxiliary lemmas

- `map_matrixVec`, `map_quad`: ring homomorphisms commute with `matrixVec` and `quad`.
- `ΓSpecIso_hom_testRingHom_self`: the ring map of the identity test scheme of `Spec K`, read
  through `ΓSpecIso`, is the identity.
- `ΓSpecIso_hom_algebraMap_appTop`: the global sections of `Spec K → Spec R` read through
  `ΓSpecIso` are `algebraMap R K`.
- `specAlgebraMapOver R K`: `Spec K → Spec R` as a test scheme over `Spec R`.
- `baseChangePointsEquiv_baseChangeSectionHom`: the base change of an integral section, as a
  point over `Spec K` of the original group, is the composite with `Spec K → Spec R`.

## Chart coordinates of rational points

- `chartVec he he' hb g : Fin d → K` and `chartCenter he he' hb g : Fin m → K`: the chart
  coordinates of a rational point `g` of `U_K`, that is, the coordinates of
  `basePointsEquiv he he' hb (Over.mk (𝟙 _)) g` read in `K` through `ΓSpecIso`.
- `eq_of_chartVec_eq_of_chartCenter_eq`: a rational point of `U_K` is determined by its chart
  coordinates.

## Integral points

- `AdaptedChart.sectionVec x`, `AdaptedChart.sectionCenter x`: the coordinates in `R` of an
  integral section `x` of `D.group`. `AdaptedChart.exists_section`: every pair of integral
  vectors arises.
- `AdaptedChart.basePointsEquiv_integralPointMap`: the chart point of the generic image of `x`
  is the coordinate change applied to the coordinates of `x` (`basePointsEquiv_genericIso`).
- `AdaptedChart.chartVec_integralPointMap`, `AdaptedChart.chartCenter_integralPointMap`: the
  generic image of `x` has chart coordinates `B_V a` and `B_W b + q(a)`, where `a`, `b` are the
  coordinates of `x` pushed to `K`.
- `AdaptedChart.mem_integralPoints_iff`: `g ∈ (D.model he he' hb).integralPoints` iff
  `chartVec g = B_V a` and `chartCenter g = B_W b + q(a)` for some `a ∈ Rᵈ`, `b ∈ Rᵐ`. The
  forward direction is the previous computation. For the converse, take the section with
  coordinates `(a, b)` (`exists_section`) and compare chart coordinates
  (`eq_of_chartVec_eq_of_chartCenter_eq`).
