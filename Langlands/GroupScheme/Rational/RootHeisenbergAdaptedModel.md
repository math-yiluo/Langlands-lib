# Integral models of a multipliable root group from adapted chart data

Lean module: `Langlands.GroupScheme.Rational.RootHeisenbergAdaptedModel`, namespace
`Langlands.GroupScheme.RelativeRoot.HeisenbergNormalForm`.

Let `N` be a Heisenberg normal form of the root group `U` of a multipliable relative root over
a field `k`. Let `e`, `e'` be natural vector coordinates on `V = U/U₂` and on `U₂`, in which the
cocycle is bilinear. By `chartEquiv` (module `RootHeisenbergChartGroup`), the points of `U` are
the vector bilinear coordinates `(x, w)` with the chart coefficients. Let `R` be a domain with
fraction field `K ⊇ k`.

The module builds, from *adapted chart data*, an integral model over `R` of the base change
`U_K`. The model is the vector bilinear coordinate group over `R` with integral cocycle
coefficients `c`. Its generic fibre is identified with `U_K` by
`(a, b) ↦ incl(B_W b + q(a)) · sec(B_V a)`. Compare the smooth models of the root groups of
multipliable roots in Kaletha–Prasad, *Bruhat–Tits Theory: A New Approach* (2023). For the
unitary group `U_{L/K}` the coordinate change (C.4.1) gives the group law
(C.4.2) on `Y × Z`. Lemma C.4.2 identifies the filtration subgroup with a product of lattices
`Y_r × Z_s`, and Corollary C.4.3 builds the model from it (§C.4, pp. 700–701). Remark C.5.5
(pp. 706–707) describes this model as a product of two vector groups whose group law is twisted
by a bilinear map. Proposition C.5.1 passes
to the root groups of a quasi-split group by Weil restriction (§C.5, pp. 703–704). The general
construction is internal to the Library.

## Test-scheme ring maps

- `testRingHom T : K →+* Γ(T)` for a test scheme `T` over `Spec K` (`testRingHom_apply`). It is
  compatible with viewing `T` over `Spec A` through `A → K` (`testRingHom_map`) and with
  morphisms of test schemes (`testRingHom_comp`). `algebraMap_algΓ`: it is the algebra map of
  `Γ(T)` as an object of `algΓ`.

## Adapted chart data

- `AdaptedChart N e e' R K`: invertible matrices `BV` (`d × d`) and `BW` (`m × m`) over `K`, a
  quadratic form `q` over `K`, and coefficients `c` in `R`. The field `compat` is the
  compatibility `IsQuadCompatible` (module `VectorBilinearCoordinateChange`) of
  `(B_V, B_W, q)` with the cocycles `c` (pushed to `K`) and the chart coefficients of `N`
  (pushed to `K`).
- `matrixVec_eq_vecMul`, `matrixVec_map_inv_matrixVec_map`, `matrixVec_map_matrixVec_map_inv`:
  `matrixVec` of a matrix is multiplication by it, so `matrixVec` of `B` and `B⁻¹` (after any
  ring map) are inverse.
- `AdaptedChart.compat_testRingHom`: compatibility over the global sections of every test
  scheme. `AdaptedChart.quadEquiv T`: the coordinate change `(a, b) ↦ (B_V a, B_W b + q(a))` over
  `Γ(T)`, as a multiplicative equivalence (`Coordinates.quadMap_bijective`); `quadEquiv_apply`.

## The points of the model and of `U_K`

- `basePointsEquiv he he' hb T`: the points of `U_K` over a test scheme `T` over `Spec K`, as
  chart coordinates. These are the points of `U` over `T` viewed over `Spec k`
  (`GroupScheme.baseChangePointsEquiv`), read through `chartEquiv`.
- `AdaptedChart.group`: the vector bilinear coordinate group scheme over `R` with cocycle `c`.
  `AdaptedChart.coeffCongr T` reads its coefficients in `Γ(T)`.
- `AdaptedChart.genericPointsEquiv T`: the points of the generic fibre of `D.group` over `T`,
  carried to chart coordinates by `quadEquiv` (`genericPointsEquiv_apply`).
- `chartCoeff_map_eq`, `chartRes f`: restriction of chart coordinates along a morphism `f` of
  test schemes. `chartEquiv_chartRes`, `basePointsEquiv_naturality` and
  `AdaptedChart.genericPointsEquiv_naturality` say that both identifications are natural.

## The model

- `AdaptedChart.model he he' hb : IntegralModel R K (U_K)`. Its group is `D.group`
  (`model_group`), which is affine, flat and of finite type. Its generic isomorphism is
  `isoOfPointModels` (module `Multiplicative`) applied to the two natural identifications with
  chart coordinates.
- `AdaptedChart.model_isSmooth`: the model is smooth.
- `AdaptedChart.basePointsEquiv_genericIso`: on points over every test scheme over `Spec K`, the
  generic isomorphism is the chart identification.
