# The weight of the cone integral over `𝔞_Q` in coroot coordinates

Module `Langlands.Global.AdelicSplitComponentConeWeight`, namespaces `Langlands.Analysis`,
`Langlands.Global.AdelicGroupPoints` and `Langlands.Global.ArthurTruncation`.

## Purpose

Let `Q` be the standard parabolic subgroup with `Δ_0^Q = SQ ⊆ Δ_0`. Lapid (*On Arthur's
asymptotic inner product formula of truncated Eisenstein series*, 2011, §7, p.324) evaluates the
signed summands `(−1)^{dim 𝔞_Q^G} I_Q(·, ·, τ̂_Q, T, ω)` of `J_1(T, ω)`, for pairs of
constant-term contributions of Eisenstein series, as

`vol(𝔞_Q^G / L_Q) e^{⟨Λ + ω, T_Q⟩} ∏_{α ∈ Δ_Q} ⟨Λ + ω, α^∨⟩⁻¹ ·
  ∫_K I^{M_Q}(·k, ·k, T, ω) dk`, `Λ = x + x̄' − 2ρ_Q`,

without a sign. Lapid assumes `T ∈ 𝔞_0^G` (p.318), and `T_Q` is the projection of `T` to
`𝔞_Q`. The modules of the Library derive from this computation the signed formula for the
regularized integral `I_Q(φ, ψ, τ̂_Q, T, ω)` itself, for an arbitrary truncation parameter
`T ∈ 𝔞_0` and two forms on which the split component of `M_Q(𝔸)` acts by the exponents `x`,
`x'`:

`I_Q(φ, ψ, τ̂_Q, T, ω) = (−1)^{dim 𝔞_Q^G} vol(𝔞_Q^G / L_Q) e^{ex(T − T_G)}
  ∏_{α ∈ Δ_Q} ex(α^∨)⁻¹ · ∫_K I^{M_Q}(φ(· k), ψ(· k), T, ω) dk`,

where `ex(H) = ⟨Λ + ω, H_Q⟩` is the linear form `coneExponent` below. For `T ∈ 𝔞_0^G` the
exponent `ex(T − T_G) = ⟨Λ + ω, T_Q⟩` is Lapid's. For general `T` it must be taken at
`T − T_G`: a shift of `T` by `b ∈ 𝔞_G` would multiply `e^{ex(T)}` by `e^{ex(b)}`, which need not
be `1`, while the integration over the split component removes the direction `𝔞_G`.
The factor comes from the integral of `e^{⟨Λ + ω, X⟩} τ̂_Q(X − T)` over `X ∈ 𝔞_Q^G`; each of
the `dim 𝔞_Q^G` convergent half-line integrals contributes one minus sign
(`prod_neg_cexp_coneExponent_div`). This module
contains the part of the computation that takes place in `𝔞_0 = V T` and in `ℝ^n ≅ 𝔞_Q`: the
definitions of the exponent, of the weight on `ℝ^n` and of the factor, the pointwise identity
that produces the weight, and its integral. It uses the coordinates
`corootCentreEquiv : ℝ^{Δ_0 ∖ SQ} × ℝ^m ≃ ℝ^n` of the module
`Langlands.Global.AdelicSplitComponentCorootCoordinates`, for a basis `c_1, …, c_m` of `𝔞_G`,
and the change of variables of `Langlands.Analysis.ParallelepipedChangeOfVariables`.

Notation: `Δ_0` is `simpleFinset`, `ϖ_α` are the weights `ArthurRelative.weight` for `Δ_0`,
`H_Q`, `H_G` are the projections of `H ∈ 𝔞_0` to `𝔞_Q`, `𝔞_G` (`ArthurRelative.levelProjection`),
`α^∨` is `corootVector D α`. As in the module of the coordinates, the parabolic subgroup is the
standard one of a set `J` of characters with a proof of `J = SQ`.

## Elementary identities

* `Langlands.Analysis.prod_indicator_Ioi_cexp`: `∏_α 1[w_α > a_α] e^{z_α w_α}` is
  `e^{∑_α z_α w_α}` if `w_α > a_α` for all `α`, and `0` otherwise.
* `Langlands.Analysis.cexp_factorization_identity`: if `e^{r₂} = 1`, then
  `e^{−2r₁} e^{o₁} / e^{p₂ + o₂} = e^{(p₁ − 2r₁ + o₁) − (p₂ − 2r₂ + o₂)} e^{−p₁}`.
* `Langlands.Analysis.exists_measurable_integrable_integral_eq_one`: the indicator of the unit
  cube of `ℝ^m` is measurable and integrable with integral `1`.
* `AdelicGroupPoints.cexp_modulus_mul_div_eq`: for parameters `x`, `x'` of a group `P`,
  `Λ = x + x̄' − 2ρ_P` and `lam, lamG ∈ Hom(X^*(P), ℝ)` with `e^{⟨ρ_P, lamG⟩} = 1`,
  `e^{⟨−2ρ_P, lam⟩} e^{o₁} / e^{⟨x + x̄', lamG⟩ + o₂} =
  e^{(⟨Λ, lam⟩ + o₁) − (⟨Λ, lamG⟩ + o₂)} e^{⟨−(x + x̄'), lam⟩}`. It is the preceding identity,
  with `−2ρ_P + ρ_P + ρ_P = 0` (`InducedInnerProductIntegrable.neg_modulus_add_half_add_half`).

## Coroot coordinates

* `sum_apply_corootVector_mul_weight`: for a linear form `L` on `𝔞_0` with `L(H_Q) = L(H)`,
  `∑_{α ∈ Δ_0 ∖ SQ} L(α^∨) ϖ_α(H) = L(H) − L(H_G)`. Proof: `H_Q − H_G = ∑_α ϖ_α(H) (α^∨)_Q`
  (`ArthurRelative.splitCoordinateVector_weightCoordinates`).
* `tauHat_eq_ite_weight`: `τ̂_Q(H − T) = 1` if `ϖ_α(H) > ϖ_α(T)` for all `α ∈ Δ_0 ∖ SQ`, and `0`
  otherwise (`ArthurRelative.tauHat_eq`).
* `integrable_and_integral_coneWeight`: for `a_α ∈ ℝ`, `z_α ∈ ℂ` with `Re z_α < 0` and `θ`
  integrable on `ℝ^m`, the function `Y ↦ ∏_α 1[s_α > a_α] e^{z_α s_α} · θ(s|_{ℝ^m})`,
  `s = A⁻¹ Y`, `A = corootCentreEquiv`, is integrable on `ℝ^n` with integral
  `vol · ∏_α (−e^{z_α a_α} / z_α) · ∫ θ`, where `vol` is the volume of the parallelepiped
  spanned by the coordinates of the images of the `α^∨` and of the `c_r`. This is
  `Langlands.Analysis.integrable_and_integral_orthant_exp_comp_symm` with
  `corootCentreEquiv_single`.

## The exponent, the central factor, the cone weight and the factor

* `coneExponent SQ J x x' ω` is the linear form
  `ex(H) = ⟨Λ, H_Q⟩ + ω(H_Q)` on `𝔞_0`, `Λ = x + x̄' − 2ρ_Q` (`coneExponent_apply`): the first
  term pairs `Λ` with the image of `H` in `Hom(X^*(Q), ℝ)` (`toCharacterDual`).
* `centralFactor J x x' ω c y = e^{⟨x + x̄', w_Q⟩ + ω(w)}`, `w = ∑_r y_r c_r`. It does not vanish
  (`centralFactor_ne_zero`) and is measurable in `y` (`measurable_centralFactor`: it is the
  exponential of a linear form on `ℝ^m`).
* `coneWeight … x x' ω T θ` is the function
  `Θ(Y) = ∏_α 1[s_α > ϖ_α(T)] e^{ex(α^∨) s_α} · θ(s|_{ℝ^m})`, `s = A⁻¹ Y`, on `ℝ^n`; it is
  measurable when `θ` is (`measurable_coneWeight`).
* `coneFactor SQ J e c x x' T ω` is
  `vol · (−1)^{|Δ_0 ∖ SQ|} e^{ex(T − T_G)} / ∏_{α ∈ Δ_0 ∖ SQ} ex(α^∨)`, with `vol` the volume of
  the parallelepiped above; for `J = SQ` this volume is `corootCovolume`.
* `coneFactor_ne_zero`: `coneFactor ≠ 0` at every `ω` with `ex(α^∨) ≠ 0` for all
  `α ∈ Δ_0 ∖ SQ`. The volume is positive
  (`Langlands.Analysis.volume_parallelepiped_linearEquiv_pos`): by `corootCentreEquiv_single`
  the parallelepiped is spanned by the images of the coordinate vectors under the linear
  isomorphism `corootCentreEquiv`.

## The splitting identity

`coneWeight_splitting`. Let `H ∈ 𝔞_0` and `y ∈ ℝ^m` with `∑_r y_r c_r = H_G`, and suppose
`e^{⟨ρ_Q, H_G⟩} = 1`. Then for every `κ ∈ ℂ`

`e^{⟨−2ρ_Q, H⟩} · (κ e^{ω(H_Q)} τ̂_Q(H − T)) · θ(y) / E(y) = Θ(Y(H)) · (e^{⟨−(x + x̄'), H⟩} κ)`,

where `Y(H) ∈ ℝ^n` are the coordinates of the image of `H` in `Hom(X^*(Q), ℝ)` and `E` is the
central factor. Proof: `A⁻¹ Y(H) = ((ϖ_α(H))_α, y)` (`corootCentreEquiv_symm_apply`), so
`Θ(Y(H))` is `[ϖ_α(H) > ϖ_α(T) for all α] · e^{∑_α ex(α^∨) ϖ_α(H)} · θ(y)`
(`prod_indicator_Ioi_cexp`). The indicator is `τ̂_Q(H − T)` (`tauHat_eq_ite_weight`). The form
`ex` factors through the projection to `𝔞_Q` (`toCharacterDual_levelProjection`), so
`∑_α ex(α^∨) ϖ_α(H) = ex(H) − ex(H_G)` (`sum_apply_corootVector_mul_weight`), and
`(H_G)_Q = H_G`. The remaining identity between exponentials is `cexp_modulus_mul_div_eq`.

## The integral of the cone weight

* `prod_neg_cexp_coneExponent_div`:
  `∏_α (−e^{ex(α^∨) ϖ_α(T)} / ex(α^∨)) = (−1)^{|Δ_0 ∖ SQ|} e^{ex(T − T_G)} / ∏_α ex(α^∨)`, by
  `sum_apply_corootVector_mul_weight` for `H = T`.
* `integrable_and_integral_coneWeight_eq`: if `Re ex(α^∨) < 0` for all `α ∈ Δ_0 ∖ SQ` and `θ` is
  integrable, then `Θ` is integrable on `ℝ^n` and `∫ Θ = coneFactor · ∫ θ`. This is
  `integrable_and_integral_coneWeight` with `a_α = ϖ_α(T)`, `z_α = ex(α^∨)` and the preceding
  identity. The sign `(−1)^{|Δ_0 ∖ SQ|}` comes from `∫_a^∞ e^{z t} dt = −e^{z a} / z`.
