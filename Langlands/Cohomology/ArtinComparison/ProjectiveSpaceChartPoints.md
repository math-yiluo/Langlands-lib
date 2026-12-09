# Complex points of relative projective space in the standard charts

Let `Y` be a scheme over `Spec ℂ` and `ℙⁿ_Y = complexProjectiveSpace n Y` (module
`ProjectiveSpaceModuleDirectImageComparison`), with projection
`complexProjectiveSpaceProjection n Y`. This module describes the complex points of `ℙⁿ_Y` by a
base point `y ∈ Y(ℂ)` and homogeneous coordinates `w`, computes the values of chart functions at
these points, and shows that holomorphic functions on `ℙⁿ_Y(ℂ)` are analytic along the affine
charts of each fibre. All declarations live in the namespace
`Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Values at complex points

- `pointLeft x` is the morphism `Spec ℂ ⟶ Z` underlying a complex point `x` of a complex scheme
  `Z`; `rationalPointEquiv_symm_left'` identifies it with the point used by
  `complexLocalValue`.
- `top_le_preimage_of_mem`: if `x` lies over the open `U`, then `pointLeft x` maps `Spec ℂ`
  into `U`. `complexLocalValue_eq_appLE`: the value of `a ∈ Γ(Z, U)` at `x` is the pullback of
  `a` along `pointLeft x`, read in `Γ(Spec ℂ) = ℂ`.
- `chartEval_eq_of_ratio`, `chartEval_smul`, `chartEval_congr`: ring maps out of the chart ring
  are determined by their values on the ratios `X l / X i`, and the chart evaluation of
  `ProjectiveSpaceChartMaps` does not change when `w` is multiplied by a scalar `c` (with `c • w`
  still a unit in coordinate `i`).

## Chart points

- `toIntegral Y` is the projection of `ℙⁿ_Y` to the integral model `ℙⁿ_ℤ`, `chartOpenOver Y i` the
  standard open `D₊(X i)` of `ℙⁿ_Y`, and `scalarsToΓ` the embedding `ℂ → Γ(Spec ℂ, ⊤)`.
- `chartPoint Y i y w hw` (for `w i ≠ 0`) is the complex point of `ℙⁿ_Y` over `y` with
  homogeneous coordinates `w`, defined as the chart map (`chartMap`) with first component
  `pointLeft y` and ring map `chartEval i w` (`pointLeft_chartPoint`).
- `chartPoint_mem`: it lies in the chart `D₊(X i)`. `chartPoint_proj`: it lies over `y`.
- `complexLocalValue_chartPoint`: the value at `chartPoint Y i y w` of the pullback to `ℙⁿ_Y` of
  the chart function `Proj.awayToSection r` is `chartEval i w r`. So `X^α / X i ^ D` takes the
  value `w^α / w i ^ D`.
- `chartPoint_eq`: the point does not depend on the chart `i` in which it is read, provided both
  coordinates are nonzero (`chartMap_chartEval_eq`). `chartPoint_smul`: it depends on `w` only up
  to a nonzero scalar. `chartPoint_congr` replaces `w` by an equal vector.
- `fibrePoint Y i y z` is the chart point with coordinates `(z₀, …, 1, …, zₙ₋₁)`, the `1` in
  position `i` (`Fin.insertNth i 1 z`). `exists_eq_fibrePoint`: every complex point in
  `D₊(X i)` is the fibre point over its image in `Y` for some `z ∈ ℂⁿ`. The proof writes the point
  as a chart map (`exists_eq_chartMap`), and its ring map as a chart evaluation (`eq_chartEval`).

## Holomorphy along the fibres

- `PolyTest m` is the affine space `Spec ℂ[z₁, …, z_m]` over `ℂ`, with coordinate functions
  `polyCoord m j`. Its complex points are identified with `ℂᵐ` by `polynomialPointEquiv m`
  (module `EtaleCoordinateValues`); `appTop_polynomialPointEquiv` and
  `complexLocalValue_top_polyCoord` compute values of polynomials at these points.
- `etale_polyCoords`: the coordinate functions form étale coordinates on `PolyTest m`, and
  `etaleCoordinateValues_poly` states that their values at the point `z` are `z`.
- `analyticAt_of_isComplexAnalyticAt_poly`: a function on the complex points of `PolyTest m`
  that is complex analytic in the sense of `IsComplexAnalyticAt` is analytic in `z ∈ ℂᵐ`. The
  values of regular functions are analytic in the étale coordinates
  (`exists_analyticAt_complexLocalValue`), and `IsComplexAnalyticAt` composes an analytic
  function with finitely many of them.
- `fibreMap Y i y : PolyTest n ⟶ ℙⁿ_Y` is the affine chart of `X i` in the fibre over `y`, the
  chart map with homogeneous coordinates `(z₀, …, 1, …, zₙ₋₁)` in `ℂ[z]`. `fibreMap_apply`: it sends
  the point `z` to `fibrePoint Y i y z`.
- `analyticAt_fibrePoint`: if `g` is complex analytic at `fibrePoint Y i y z` on `ℙⁿ_Y(ℂ)`, then
  `z' ↦ g (fibrePoint Y i y z')` is analytic at `z`. The proof pulls `g` back along `fibreMap`
  (`IsComplexAnalyticAt.pullback`) and applies `analyticAt_of_isComplexAnalyticAt_poly`.
