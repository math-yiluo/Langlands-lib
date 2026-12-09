# The direct image of the twists of complex projective space is free

Let `Y` be a reduced scheme, locally of finite type over `Spec ℂ`, `π : ℙⁿ_Y ⟶ Y` the projection
(`proj n Y`) and `U` an open subscheme of `Y`. This module proves that every algebraic section of
the twist `𝒪(D)` (`twistX n D Y`) over `π⁻¹(U)` is uniquely of the form `∑_α c_α X^α` with regular
functions `c_α` on `U` (`algCombination_bijective`). So `π_* 𝒪(D)` is free on the monomials of
degree `D`. Over an affine base this is the classical description of `π_* 𝒪(D)` by the forms of
degree `D`; `ProjectiveSpaceTwistCoordinates` proves the analytic counterpart.

The proof does not compute with graded rings. It deduces the algebraic statement from the
holomorphic one (`exists_eq_monomialCombination`, `eq_zero_of_monomialCombination_eq_zero`):

- uniqueness, because analytification is injective on the regular functions of a reduced scheme
  locally of finite type over `ℂ`;
- existence, because the holomorphic coefficients of the analytification of an algebraic section
  are fixed linear combinations of its values at finitely many constant sections, hence regular
  functions.

All declarations live in the namespace `Langlands.Cohomology.ArtinComparison.TwistFrames`.

## Instances

- `isReduced_complexProjectiveSpace`: `ℙⁿ_Y` is reduced when `Y` is, since `ℙⁿ_Y ⟶ Y` is smooth
  (`SmoothReducedBase.isReduced_of_smooth_of_isReduced`).
- `locallyOfFiniteType_complexProjectiveSpace`: `ℙⁿ_Y` is locally of finite type over `ℂ` when
  `Y` is.

## Values at complex points

- `complexLocalValue_constants`, `complexLocalValue_constants_res`: the constant function `μ`
  (`constants Y μ`, restricted to any open) takes the value `μ` at every complex point.
- `complexLocalValue_constantSection_appLE`: pulling back a regular function `r` on `ℙⁿ_Y` along
  the constant section with homogeneous coordinates `w` (`constantSection`) gives the function
  `y ↦ r(chartPoint Y i y w)`.

## Injectivity of analytification on sections of the twist

`eq_zero_of_unit_twistX_eq_zero`: a section `h` of `𝒪(D)` over an open `O` of `ℙⁿ_Y` whose image
under the unit of the analytification adjunction is zero is zero. On each chart `O ∩ D₊(X k)` the
coordinate of `h` in the frame `X k ^ D` has zero analytification (`LocalFrame.unit_frameBasis_repr`),
so it vanishes by `complexAnalytification_injective_of_isReduced` (module
`ProjectiveLocallyFreeHomAlgebraizationReduction`) applied to the reduced scheme `ℙⁿ_Y`. The charts
cover `O` (`sheafOfModules_eq_zero_of_cover`).

## Algebraic combinations of monomials

- `proj n Y` is the projection `ℙⁿ_Y ⟶ Y` of schemes, and `proj_preimage_le` places `π⁻¹ U` inside
  the domain of the monomial sections.
- `monomialOver n D Y α U` is the monomial section `X^α` restricted to `π⁻¹ U`, and
  `algCombination n D Y U c` the section `∑_α π^*(c_α) · X^α` over `π⁻¹ U`, for `c_α ∈ Γ(Y, U)`.
  `algCombination_sub` states that it is additive in `c`.
- `preimageAn_le`, `preimageAn_ge`: the complex points of `π⁻¹ U` are the complex points of `ℙⁿ_Y`
  over the complex points of `U` (`complexPointSchemePreimageIso`).
- `unit_monomialOver`, `restrict_unit_monomialOver`: the analytification of `monomialOver α U` is
  the holomorphic monomial section `monomialOn α` on these points.
- `restrict_analytification_proj`: the analytification of `π^* a` is the pullback along `π` of
  the analytification of `a`.
- `restrict_unit_algCombination`: hence the analytification of `∑_α c_α X^α` is
  `monomialCombination n D Y U (cᵃⁿ)`, the holomorphic combination with coefficients the
  analytifications of the `c_α`.

## Algebraic coefficients

- `algCoord n D Y i t` is the coordinate of a section `t` of `𝒪(D)` over `O` in the frame
  `X i ^ D` (the inverse image of `chartFrame n D i`), a regular function on `O ∩ D₊(X i)`.
- `coordFun_restrict_unit`: the holomorphic chart coordinate `coordFun i` of the analytification
  of `t` is the value of `algCoord n D Y i t`. The proof uses naturality of the unit,
  `LocalFrame.frameBasis_repr_restrict` and `LocalFrame.unit_frameBasis_repr`.
- `le_constantSection_preimage`: a constant section `Y ⟶ ℙⁿ_Y` maps `U` into `π⁻¹ U ∩ D₊(X i)`
  (`chartMap_fst`, `chartMap_preimage`).
- `gridW τ` is the vector `(1, τ₁, …, τₙ)` for a grid point `τ ∈ {0, …, D}ⁿ` (`gridW_zero`: its
  coordinate `0` is nonzero); `complexAnalytification_apply` is the value of an analytified
  regular function.
- `exists_algCoefficients`: let `t` be a section of `𝒪(D)` over `π⁻¹ U` whose analytification is
  `∑_α a_α X^α` on the complex points over `U`. Then each `a_α` is the analytification of a
  regular function `g_α` on `U`. Take the numbers `μ_{α,τ}` of `exists_coeff_eq_sum_gridPoint`
  and set

    `g_α = ∑_τ μ_{α,τ} · σ_τ^*(algCoord n D Y 0 t)`,

  where `σ_τ` is the constant section with homogeneous coordinates `gridW τ`. At `y`, the value of
  `σ_τ^*(algCoord 0 t)` is `coordFun 0` of the analytification of `t` at the fibre point over `y`
  with affine coordinates `τ` (`complexLocalValue_constantSection_appLE`,
  `coordFun_restrict_unit`), that is `∑_β a_β(y) (gridW τ)^β`
  (`coordFun_monomialCombination_fibrePoint`). So `g_α(y) = a_α(y)` by the choice of `μ`.

## Freeness

- `restrict_preimageAn_injective`: restriction of holomorphic sections from the complex points of
  `π⁻¹ U` to the complex points over `U` is injective; the two opens are equal.
- `algCombination_bijective`: `c ↦ ∑_α c_α X^α` is a bijection from `Γ(Y, U)^{exponents}` onto the
  sections of `𝒪(D)` over `π⁻¹ U`. Injectivity: if `∑_α c_α X^α = 0`, its analytification
  `∑_α cᵃⁿ_α X^α` is zero, so every `cᵃⁿ_α = 0` (`eq_zero_of_monomialCombination_eq_zero`) and every
  `c_α = 0` (`complexAnalytification_injective_of_isReduced`). Surjectivity: for a section `t`,
  write its analytification as `∑_α a_α X^α` (`exists_eq_monomialCombination`) and take regular
  `g_α` with `gᵃⁿ_α = a_α` (`exists_algCoefficients`). The analytification of `t − ∑_α g_α X^α` is
  zero, so `t = ∑_α g_α X^α` by `eq_zero_of_unit_twistX_eq_zero`.
