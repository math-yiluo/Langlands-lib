# Coordinates on `𝔞_P^Q` for the cone integral of a `Γ'` term

Module `Langlands.Global.AdelicRelativeTruncationGammaTermConeFit`, namespace
`Langlands.GroupScheme.ArthurRelative`.

Let `P ⊆ Q` be standard parabolic subgroups with `Δ_0^P = J ⊆ K = Δ_0^Q`, and let `D` be relative root
reflection data. Arthur computes the integral over the split part `𝔞_P^Q` of a term of his `Γ'`
expansion as a cone integral (Arthur 1981, *The trace formula in invariant form*, §2, Lemma 2.2,
pp.15–16). This module supplies the coordinates on `𝔞_P^Q` and the hypotheses that the cone integral
theorem `ConeIntegral.coneIntegral_isPolyExpWithin` needs.

## Coordinates

* `weight_eq_zero_of_mem_corootSpan`, `weight_levelProjection_of_not_mem`: for `α ∈ K ∖ J` the weight
  `ϖ^Q_α` vanishes on the coroot span of `J`, so `ϖ^Q_α(H_P) = ϖ^Q_α(H)`.
* `splitCoordinateVector`: the linear map `x ↦ ∑_{α ∈ K ∖ J} x_α (α^∨)_P` from `ℝ^{K ∖ J}` to `𝔞_0`,
  where `(α^∨)_P` is the projection `levelProjection J α^∨`. Its values lie in `𝔞_P`
  (`splitCoordinateVector_mem_rootAnnihilator`) and in the coroot span of `K`
  (`splitCoordinateVector_mem_span`). In these coordinates the weights `ϖ^Q_α` are the coordinate
  functions (`weight_splitCoordinateVector`), because `ϖ^Q_α(β^∨) = δ_{αβ}` for `α, β ∈ K`
  (Library `weight_coroot`).
* `eq_levelProjection_of_mem`, `span_projectedCoroots_le_range`: the map reaches every projected coroot
  of `K ∖ J`.
* `eq_zero_of_mem_leviCorootSpace`: a vector of `𝔞_P^Q = 𝔞_P ∩ 𝔞_0^Q` on which all `ϖ^Q_α`, `α ∈ K ∖ J`,
  vanish is zero. The Library theorem `standardLeviRealDecomposition` identifies `𝔞_P^Q` with the span
  of the projected coroots.

## The cone hypotheses

The cone integral uses the root forms `a_α(x) = α(v(x))` (`coneRootForm`) and the weight forms
`w_α(x) = x_α` (`coneWeightForm`), `v = splitCoordinateVector`.

* `mixed_bijective`: for every set `S` of roots of `K ∖ J`, the values `α(v(x))`, `α ∈ S`, and `x_α`,
  `α ∉ S`, are linear coordinates. For injectivity, take `x` whose mixed coordinates are all zero.
  The roots in `J` vanish on `v(x)` by construction and the roots in `S` vanish by the mixed
  coordinate hypothesis. Thus `v(x)` lies in `𝔞_{P'}^Q` with `Δ_0^{P'} = J ∪ S`. The weights indexed
  by `K ∖ (J ∪ S)` also vanish by the mixed coordinate hypothesis. Therefore
  `eq_zero_of_mem_leviCorootSpace` gives `v(x) = 0`, and its weight coordinates give `x = 0`.
  Injectivity implies surjectivity for this linear endomorphism of a finite-dimensional space.
* `gammaProd_eq_gammaPrime`: the product `∏_α ([α(v(h)) > 0] − [h_α > x_α])` of the cone integral is
  Arthur's `Γ'^Q_P(v(h), v(x))`, by the product formula `gammaPrime_eq_prod`. Here `levelProjection_eq_self`
  is used: `H_P = H` on `𝔞_P`.
* `cone_support_bounded`: for fixed `x`, the support of this product is bounded. By Arthur's Lemma 2.1
  (`exists_abs_eval_le_of_gammaPrime_ne_zero`) the root values `α(v(h))` are bounded there, and they are
  linear coordinates (`mixed_bijective` with `S` all of `K ∖ J`).

## The exponents

`splitCoordinateVector_conePoint`: the vertex of the cone of `S` at the weight coordinates
`(ϖ^Q_α(X))_α` of `X ∈ 𝔞_0` is `v⁻¹` of `(X − X_Q)_{P'}`, with `Δ_0^{P'} = J ∪ S`. Both vectors lie in
`𝔞_{P'}^Q` and have the same weights `ϖ^Q_α`, `α ∉ J ∪ S` (`levelProjection_mem_span`,
`weight_levelProjection_of_not_mem`). The exponents `λ ∘ conePoint S` produced by the cone integral
are therefore the forms `X ↦ λ(((X − X_Q)_{P'}))` of `relativeGammaTermExponent`.

## Positivity of the cone directions

The cone integral theorem needs a linear form that is negative on the directions of all cones. Here it
is `coneNegativeForm`, `h ↦ −∑_α h_α`.

* `exists_weight_eq_sum_eval`: a weight `ϖ^Θ_β` is `∑_{k ∈ Θ} c_k k(·)` with `c_k ≥ 0` and `c_β ≥ 1/2`.
  The coefficients are a row of the inverse of the Cartan block of `Θ` (Library
  `cartanBlock_inv_nonneg'`, `half_le_cartanBlock_inv_self`, `weightCoordinate_eq_sum`).
* `weight_nonneg_of_eval_nonneg`: hence if all simple roots of `Θ` are nonnegative on `Y`, so are the
  weights of `Θ`, and `ϖ^Θ_β(Y) > 0` when `β(Y) > 0`.
* `eval_realCoroot_nonpos`: `α(β^∨) ≤ 0` for distinct simple roots `α, β` (Library
  `simple_pairing_nonpos`).
* `eq_sum_weight_smul_realCoroot`: a vector `X` of the coroot span of `K` is `∑_{β ∈ K} ϖ^K_β(X) β^∨`.
* `cone_direction_nonneg`: if the mixed coordinates of `h` for `S` are the standard basis vector of
  `i₀`, then `h_α ≥ 0` for all `α` and `h_{i₀} > 0`. Write `H = v(h)` and `S' = J ∪ S`. For `α ∉ S'`
  the coordinate `h_α` is `0` or `1`. Split `H = X + Y` with `Y = ∑_{β ∉ S'} ϖ^Q_β(H) β^∨`, so that `X`
  lies in the coroot span of `S'`. The coefficients of `Y` are nonnegative, so every root `α ∈ S'`
  satisfies `α(X) ≥ α(H) ≥ 0` (`eval_realCoroot_nonpos`). For `α ∈ S` the weights of `Y` vanish, so
  `h_α = ϖ^Q_α(H) = ϖ^{S'}_α(X)` (Library `weight_eq_of_mem_corootSubspace`), which
  `weight_nonneg_of_eval_nonneg` bounds below; at `α = i₀ ∈ S` one has `α(X) ≥ α(H) = 1`.
* `coneNegativeForm_neg`: therefore `−∑_α h_α < 0` at every such point.

## The integral of a `Γ'` term

* `IsPolyExpWithin.const_mul`: a constant multiple of a function in `PE_{≤ l}(A)` lies in `PE_{≤ l}(A)`.
* `weightCoordinates`: the linear map `X ↦ (ϖ^Q_α(X))_{α ∈ K ∖ J}` from `𝔞_0` to `ℝ^{K ∖ J}`.
* `gammaPrime_add_eq_gammaProd`: let `s ∈ ℝ^{K ∖ J}` have root coordinates `α(v(s)) = α(Z_P)`. Then
  `Γ'^Q_P(v(h) + Z, X)` is the cone product at `h + s` and `x'`, with `x'_α = ϖ^Q_α(X) + s_α − ϖ^Q_α(Z)`.
  By the product formula, the factor of `α` is `[α((v(h) + Z)_P) > 0] − [ϖ^Q_α(v(h) + Z − X) > 0]`. Here
  `(v(h) + Z)_P = v(h) + Z_P`, and `ϖ^Q_α(v(h)) = h_α`.
* `gammaTerm_integral_isPolyExpWithin`: **for a real-linear `λ` and a polynomial `p` of degree at most `d`
  on `ℝ^{K ∖ J}` and `Z ∈ 𝔞_0`, the function `X ↦ ∫ e^{λ(h)} p(h) Γ'^Q_P(v(h) + Z, X) dh` (Lebesgue
  measure) lies in `PE_{≤ 2^{|K ∖ J|}(d + 1)}`. Its exponents are `X ↦ λ(conePoint_S(ϖ^Q(X)))`,
  `S ⊆ K ∖ J`.** Choose `s` as above (`mixed_bijective` with `S` all of `K ∖ J`). The substitution
  `h ↦ h − s` (translation invariance of Lebesgue measure) turns the integral into
  `e^{−λ(s)}` times the cone integral of `h ↦ p(h − s)`, evaluated at `x' = ϖ^Q(X) + (s − ϖ^Q(Z))`. The
  translate `h ↦ p(h − s)` again has degree at most `d` (`polynomialFunctions_comp_add`). The cone integral
  theorem applies with the hypotheses `mixed_bijective`, `cone_support_bounded` and
  `coneNegativeForm_neg`. Translation in `x'` (`IsPolyExpWithin.comp_add_const`), pullback along
  `weightCoordinates` (`IsPolyExpWithin.comp_linear`) and the constant `e^{−λ(s)}` preserve the class.
* `gammaTerm_integral_isPolyExpWithin_levelProjection`: if `λ = Λ ∘ v` for a real-linear `Λ` on `𝔞_0`,
  the exponents are the forms `X ↦ Λ(((X − X_Q))_{P'})` with `Δ_0^{P'} = J ∪ S`, by
  `splitCoordinateVector_conePoint`. These are the forms of `relativeGammaTermExponent`, with `Λ` the pairing
  with `x + ȳ − 2ρ_R` composed with `(·)_R`.
* `gammaTerm_integrable`: for continuous `p`, the integrand `h ↦ e^{λ(h)} p(h) Γ'^Q_P(v(h) + Z, X)` is
  integrable. After the same substitution it is a translate of a constant multiple of the cone integrand,
  which is integrable because its support is bounded (`ConeIntegral.integrable_coneIntegrand` with
  `cone_support_bounded`).
