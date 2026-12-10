# Regular parts of holomorphic sections of `𝒪(D)` on `ℙⁿ_Y` in one ratio

Let `Y` be an affine scheme locally of finite type over `ℂ`, `π : ℙⁿ_Y ⟶ Y` the projection,
`D : ℕ`, and `twistAn n D Y` the analytification of `𝒪(D)` on `ℙⁿ_Y(ℂ)` (module
`ProjectiveSpaceTwistCoordinates`). Over the chart `X i ≠ 0` a holomorphic section `s` of
`𝒪(D)ᵃⁿ` is described by its coordinate `coordFun i s` in the frame `X i ^ D`, a holomorphic
function. Fix `k = i.succAbove j ≠ i` and the ratio `u = X k / X i`. This module removes from
`coordFun i s` its principal part in `u` at `u = 0`, keeping the point of `Y` and the other
ratios fixed: the result is the *regular part operator* `regOp`, the building block of the Čech
homotopies in `ProjectiveSpaceTwistCechRetraction`.

The declarations live in `Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Ratios and substitution

- `ne_zero_of_chartPoint_mem`: a chart point `chartPoint Y i y w` (with `w i ≠ 0`) lies in the
  chart of `X k` only if `w k ≠ 0` (from the transition law of the coordinate of the section `X i`).
- `chartRatio Y i x : Fin n → ℂ` lists the ratios `X (i.succAbove j) / X i` at `x`. They are
  values of sections over the chart of `X i` (`complexLocalValue`), hence `0` by convention at
  points outside that chart. `chartRatio_fibrePoint` and `proj_fibrePoint` compute them and the
  image in `Y` at fibre points; `eq_fibrePoint_chartRatio`: a point `x` in the chart of `X i` is
  the fibre point over `π x` with ratios `chartRatio Y i x`; `chartRatio_chartPoint`: at
  `chartPoint Y l y w` with `w l ≠ 0` and `w i ≠ 0` the ratios are `w (i.succAbove m) / w i`;
  `proj_chartPoint`.
- `ratioSubst Y i j x ζ` is the fibre point over `π x` whose ratios in the chart of `X i` are
  `update (chartRatio Y i x) j ζ`. For `x` in the chart of `X i` these are the ratios of `x` with
  the `j`-th replaced by `ζ`; for `x` outside it the zero-extended values of `chartRatio` enter,
  and the lemmas below that describe `x` itself assume `x` in the chart of `X i`. Lemmas:
  `chartRatio_ratioSubst`, `proj_ratioSubst`, `ratioSubst_ratioSubst` (for all `x`);
  `ratioSubst_self` (for `x` in the chart of `X i`, substituting the `j`-th ratio of `x` gives back
  `x`); `ratioSubst_mem_chartOpenAn` (the substituted point lies in the chart of `X i`, for all
  `x`); `ratioSubst_mem_chartOpenAn_succAbove` (it lies in the chart of `X k` when `ζ ≠ 0`);
  `ratioSubst_mem_chartOpenAn_of_ne` (for `x` in the intersection of the charts of `X i` and
  `X l`, `l ≠ k`, the substituted point stays in the chart of `X l`); and `ratioSubst_chartPoint`:
  at `chartPoint Y l y w` with `w l ≠ 0` and `w i ≠ 0`, the substitution replaces `w k` by
  `ζ · w i`.

## The regular part and its holomorphy

- `regFun i j s x = regPart (ζ ↦ coordFun i s (ratioSubst Y i j x ζ)) (u(x))`, with `regPart`
  from `PuncturedPlaneRegularPart`.
- `isComplexAnalyticAt_coordFun`: `coordFun i s` is holomorphic at points of the domain of `s`
  in the chart of `X i`.
- `differentiableAt_coordFun_ratioSubst`: for `x` in the chart of `X i`, the coordinate
  `ζ ↦ coordFun i s (ratioSubst Y i j x ζ)` is complex differentiable at every `ζ` whose
  substituted point lies in the domain of `s`; `differentiableOn_coordFun_ratioSubst`: it is
  holomorphic on `ℂ \ {0}` when `x` is in the chart of `X i` and all substituted points with
  `ζ ≠ 0` lie in the domain of `s`. These and the next result use the polynomial
  chart coordinates of `ProjectiveSpaceChartPolynomialCoordinates` (`exists_generators`,
  `chartCoords`, `chartSubst`) with `differentiableAt_comp_subst`.
- `isComplexAnalyticAt_regFun`: if `W ⊆ D₊(X i)(ℂ)` (hypothesis `W ≤ chartOpenAn n Y i`) and
  all substituted points `ratioSubst Y i j x ζ`, `x ∈ W`, `ζ ≠ 0`, lie in the domain of `s`,
  then `regFun i j s` is holomorphic on `W`, by
  `isComplexAnalyticAt_regPart_coords` (module `ComplexAffineOpenRegularPart`).

## Sections from coordinates

- `coordFun_eq_repr_self`, `ext_of_coordFun`: over an open inside the chart of `X i`, a section
  is determined by its coordinate in the frame `X i ^ D`.
- `twistRes` abbreviates restriction of sections; `coordFun_res`: coordinates commute with it.
- `sectionOfCoord i hWi a` is the section with coordinate `a` (via
  `LocalFrame.frameBasis (anFrame n D Y i)`), and `coordFun_sectionOfCoord`.
- `coordFun_chartPoint_transition'`: at a chart point `chartPoint Y i y w` in the domain of `s`
  with `w i ≠ 0` and `w k ≠ 0` (so in the charts of `X i` and `X k`),
  `coordFun i s = coordFun k s · (w k / w i) ^ D`.

## The regular part operator

Assume `Y` affine and locally of finite type.

- Let `s` be a section over `W₁` and `W` an open inside the chart of `X i` such that
  `ratioSubst Y i j x ζ ∈ W₁` for `x ∈ W`, `ζ ≠ 0`. Then `regSection i j hWi hsub s` is the
  scalar holomorphic function `regFun i j s` on `W` (a section of `complexHolomorphicSections`
  over `W`, holomorphic by `isComplexAnalyticAt_regFun`), and `regOp i j hWi hsub s` is the
  section of the twist `𝒪(D)ᵃⁿ` over `W` whose coordinate in the frame `X i ^ D` is that
  function (`sectionOfCoord`, `coordFun_regOp`).
- `regOp_congr` (independence of the chart): the operator in the direction of `X k` computed in
  the chart of `X i` and in the chart of `X i'` (both `≠ k`) agree on a common domain. At
  `chartPoint Y i y w` the two substitution functions differ by the factor `(w i' / w i) ^ D`
  and the rescaling `ζ ↦ (w i / w i') ζ` of the variable, under which regular parts are
  equivariant (`regPart_comp_mul`, `regPart_const_mul`), and the coordinates are related by
  `coordFun_chartPoint_transition'`.
- `regOp_res_self`: let `g` be a section over `W` (inside the chart of `X i`) with
  `ratioSubst Y i j x ζ ∈ W` for all `x ∈ W` and all `ζ` (including `0`), and let `W₁ ⊆ W` be an
  open with `ratioSubst Y i j x ζ ∈ W₁` for all `x ∈ W` and `ζ ≠ 0` (so that `regOp` is defined
  on the restriction of `g` to `W₁`). Then `regOp` of the restriction of `g` to `W₁` is `g`: the
  substitution function of `g` is entire, so it is its own regular part (`regPart_eq_of_eqOn`),
  and `ratioSubst_self` evaluates it at `x`.
- `res_regOp`: `regOp` commutes with restriction to smaller opens `V ⊆ W`, `V₁ ⊆ W₁`, when
  `ratioSubst Y i j x ζ ∈ V₁` for `x ∈ V`, `ζ ≠ 0`.
- `regOp_zero`, `regOp_add`, and `regOpHom`, the operator as an additive map.

## Provenance

SGA 1, Exposé XII, proof of Théorème 4.2, case 1), invokes the Laurent expansion of Čech
cochains of the structure sheaf `𝒪` on `B × ℙⁿ(ℂ)`, `B` a ball, and Serre, *Géométrie algébrique
et géométrie analytique*, n° 13, footnote (4) to Lemme 4, points to the direct Laurent computation
for `𝒪` on the absolute `ℙⁿ(ℂ)`; neither passage spells out how the monomials are sorted. The
selection of the nonnegative exponents in a single variable, here the ratio `X k / X i` along the
fibres of `π`, is the interpretation of those computations that is used to define the regular
part operator for the twists `𝒪(D)ᵃⁿ`. The operator, defined by one-variable Cauchy integrals
(module `PuncturedPlaneRegularPart`), and its properties are internal to the Library.
