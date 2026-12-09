# Holomorphic sections of the twists on the fibres of projective space

This module carries out the fibrewise Liouville argument for the twist `𝒪(D)` of
`ℙⁿ_Y = complexProjectiveSpace n Y`, for a scheme `Y` over `Spec ℂ`. A holomorphic section of
`𝒪(D)` is described by one function per standard chart, related by the transition functions of
`𝒪(D)`. The fibre function in the chart of `X 0` then has polynomial growth of degree `D`, so it
is a polynomial of degree at most `D`. Its coefficients are fixed linear combinations of values
at finitely many points, hence holomorphic on the base. All declarations live in the namespace
`Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Relation to the literature

The comparison of the twists `𝒪(d)` of absolute projective space with their analytic
counterparts is Serre, *Géométrie algébrique et géométrie analytique* (1956), n° 13, Lemme 5;
the relative comparison, for proper morphisms, is SGA 1, Exposé XII, Théorème 4.2, whose proof
part 1 treats the projective case. In both sources the twists are reached from the structure
sheaf by induction on the dimension, using the exact sequence of a hyperplane and the five lemma
(Serre, Lemme 5; SGA 1 XII 4.2, proof part 1, which follows Serre's argument with cohomology
groups replaced by cohomology sheaves). Laurent series enter only in the structure-sheaf case: Serre's
footnote (4) to Lemme 4 proposes them for computing the cohomology of `𝒪`, and SGA 1 XII 4.2
computes the direct images of `𝒪` on the standard Stein cover with them.

This module gives instead a direct proof of the case needed here, the sections (cohomological
degree zero) of `𝒪(D)` for `D ≥ 0`: a growth bound on each fibre, Liouville's theorem in the form
of Cauchy estimates (`exists_mvPolynomial_totalDegree_le_of_growth`, module
`ProjectiveSpaceFibrePolynomials`), and interpolation on a finite grid of points to recover the
coefficients as functions on the base.

## Constant sections

- `constants Y` is the ring map `ℂ → Γ(Y, ⊤)` given by the structure morphism.
- `constantSection Y i w hw : Y ⟶ ℙⁿ_Y` (for `w i ≠ 0`) is the section of the projection with
  constant homogeneous coordinates `w`: the chart map with first component the identity and ring
  map `chartEval i w` followed by `constants Y`. `constantSection_apply`: it sends `y` to
  `chartPoint Y i y w hw`.
- `isComplexAnalyticAt_comp_chartPoint`: if `g` is complex analytic at `chartPoint Y i y w`, then
  `y' ↦ g (chartPoint Y i y' w)` is complex analytic at `y`. This is `IsComplexAnalyticAt.pullback`
  along the constant section.
- `chartPoint_eq_fibrePoint`: the chart point with coordinates `w` is the fibre point with affine
  coordinates `w_j / w_i`.

## Auxiliary facts

- `extendSection g` extends a holomorphic function on an open `W` of complex points by zero;
  `extendSection_apply` and `isComplexAnalyticAt_extendSection` state that it agrees with `g` on
  `W` and is complex analytic at the points of `W`.
- `isComplexAnalyticAt_finset_sum`: finite sums of complex analytic functions are complex
  analytic.
- `eq_zero_of_continuous_of_ne_zero`: a continuous function on `ℂᵐ` vanishing where `z j ≠ 0`
  vanishes everywhere.

## The growth estimate

`exists_growth_bound` takes functions `G k` on `ℙⁿ_Y(ℂ)`, one for each chart, and a point `y` of
`Y(ℂ)`. The hypothesis `hhol` asks that each `G k` be complex analytic (`IsComplexAnalyticAt`) as
a germ on the ambient space `ℙⁿ_Y(ℂ)` at every point `fibrePoint Y k y z`, `z ∈ ℂⁿ`; analyticity
of the restriction `z ↦ G k (fibrePoint Y k y z)` alone would not suffice for the coefficients
below. The hypothesis `htrans` is the transition relation

  `G 0 [w] = G k [w] · (w k / w 0) ^ D`   whenever `w 0 ≠ 0` and `w k ≠ 0`.

Then `‖G 0 (fibrePoint Y 0 y z)‖ ≤ C · max 1 ‖z‖ ^ D` for some `C`. Restricting along the affine
fibre chart (`analyticAt_fibrePoint`) makes each `z ↦ G k (fibrePoint Y k y z)` an entire, hence
continuous, function on `ℂⁿ`, and the proof bounds it on the closed unit ball by compactness. For `w = (1, z)`, choose `k`
with `|w k|` maximal. Then `[w]` is the fibre point of the chart of `X k` with coordinates
`w_j / w_k` in the unit ball, and `|w k| ≤ max 1 ‖z‖`. The transition relation gives
`|G 0 [w]| = |G k [w]| · |w k| ^ D ≤ C_k · max 1 ‖z‖ ^ D`.

## Holomorphic coefficients

`exists_fibreCoefficients`: suppose that for every `y` in an open set `V` of `Y(ℂ)`, every `k` and
every `z`, the function `G k` is complex analytic as a germ on `ℙⁿ_Y(ℂ)` at `fibrePoint Y k y z`,
and that the transition relation holds over every `y ∈ V`. Then there are holomorphic functions
`f_α` on `V`, indexed by the exponents of degree `D` (`FibreExponent n D`), with

  `G 0 (fibrePoint Y 0 y z) = ∑_α f_α(y) · w^α`,  `w = (1, z)`.

For each `y` the fibre function is a polynomial of total degree at most `D`
(`exists_growth_bound` and `exists_mvPolynomial_totalDegree_le_of_growth`, applied to the entire
functions obtained by restricting along the affine fibre chart). Its coefficients are fixed
combinations `∑_t c_{α,t} G 0 (fibrePoint Y 0 y (gridPoint t))` of its values on the grid
(`exists_coeff_eq_sum_eval_gridPoint`). For a fixed grid point the map
`y ↦ fibrePoint Y 0 y (gridPoint t)` is the constant section `constantSection Y 0 w _` with
`w = (1, gridPoint t)`, so pulling the ambient germ of `G 0` back along it
(`isComplexAnalyticAt_comp_chartPoint`) shows that each such expression is a complex analytic
function of `y ∈ V`. This step uses the ambient analyticity of `G 0` in the base directions:
analyticity along each fibre alone would not make the coefficients holomorphic. The polynomial is rewritten in dehomogenized form by
`eval_eq_sum_fibreExponent`.

`fibre_eq_zero`: under the same hypotheses, if `G 0` vanishes on the fibre points of the chart of
`X 0` over `V`, then every `G k` vanishes on the fibre points of the chart of `X k` over `V`. On
the points with `w 0 ≠ 0` this follows from the transition relation, and the remaining points are
limits of these (`eq_zero_of_continuous_of_ne_zero`, using `analyticAt_fibrePoint` for
continuity).
