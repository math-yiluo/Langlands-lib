# Linear changes of variables measured by a parallelepiped, and orthant integrals

Module `Langlands.Analysis.ParallelepipedChangeOfVariables`, namespace `Langlands.Analysis`. It
uses Mathlib only.

## Purpose

The factor in Lapid's evaluation (*On Arthur's asymptotic inner product formula of truncated
Eisenstein series*, 2011, §7, p.324) comes from an integral over `𝔞_Q^G` of an exponential
against the characteristic function of a cone with edges the coroots `α^∨`, `α ∈ Δ_Q`. Where it
converges, this integral is

`(−1)^{|Δ_Q|} vol(𝔞_Q^G / L_Q) · e^{⟨Λ, (T − T_G)_Q⟩} / ∏_α ⟨Λ, α^∨⟩`,

where `vol(𝔞_Q^G / L_Q)` is the volume of the parallelepiped spanned by the coroots (Arthur, *A
trace formula for reductive groups II*, 1980, p.115) and `(T − T_G)_Q` is the projection to
`𝔞_Q` of `T − T_G`, for an arbitrary truncation parameter `T ∈ 𝔞_0` with component `T_G` in
`𝔞_G`. Lapid assumes `T ∈ 𝔞_0^G` (p.318), so that this projection is his `T_Q`; for general
`T` the exponent must be taken at `T − T_G`, since a shift of `T` by `b ∈ 𝔞_G` multiplies
`e^{⟨Λ, T_Q⟩}` by `e^{⟨Λ, b⟩}`, which need not be `1`. Each half-line integral contributes one
minus sign (`integrable_and_integral_indicator_Ioi_cexp`). Lapid's display evaluates the signed
summands `(−1)^{dim 𝔞_Q^G} I_Q` of `J_1(T, ω)` and therefore shows the factor without the sign.
This module contains the measure theory of
that evaluation, for an arbitrary linear isomorphism `A : ℝ^ι ≃ ℝ^n`; the volume of the
parallelepiped spanned by the vectors `A(e_b)` appears by uniqueness of Haar measure, so that no
determinant is computed. The statements are internal.

## Results

* `integrable_and_integral_sum_pi_prod`. For integrable `h₁_α : ℝ → ℂ` (`α ∈ ι₁`) and integrable
  `h₂ : ℝ^{ι₂} → ℂ`, the function `s ↦ ∏_α h₁_α(s_α) · h₂(s|_{ι₂})` on `ℝ^{ι₁ ⊕ ι₂}` is integrable
  with integral `∏_α ∫ h₁_α · ∫ h₂`. Proof: the measure-preserving identification
  `ℝ^{ι₁ ⊕ ι₂} ≅ ℝ^{ι₁} × ℝ^{ι₂}` (`volume_measurePreserving_sumPiEquivProdPi`), Fubini for a
  product of two functions (`integral_prod_mul`, `Integrable.mul_prod`) and for a product of
  one-variable functions (`integral_fintype_prod_volume_eq_prod`, `Integrable.fintype_prod`).
* `integrable_and_integral_comp_linearEquiv_symm`. For a linear isomorphism `A : ℝ^ι ≃ ℝ^n` and
  an integrable `g` on `ℝ^ι`, the function `Y ↦ g(A⁻¹ Y)` is integrable on `ℝ^n` and
  `∫ g(A⁻¹ Y) dY = vol(P) ∫ g`, where `P` is the parallelepiped spanned by the vectors `A(e_b)`,
  `b ∈ ι` (`parallelepiped`). Proof: the image of Lebesgue measure under `A⁻¹` is an additive Haar
  measure on `ℝ^ι`, hence `k` times Lebesgue measure (`Measure.isAddLeftInvariant_eq_smul`). The
  unit cube `[0, 1]^ι` has Lebesgue measure `1`, and its image under `A` is `P`
  (`image_parallelepiped`, `parallelepiped_single`), so `k = vol(P)`.
* `volume_parallelepiped_linearEquiv_pos`: the parallelepiped spanned by the vectors `A(e_b)` has
  positive (finite) volume. The `A(e_b)` form a basis of `ℝ^n`, the image of the coordinate
  basis under `A`, and the parallelepiped of a basis is compact with nonempty interior
  (`Module.Basis.parallelepiped`).
* `integrable_and_integral_indicator_Ioi_cexp`. For `Re z < 0` and `a ∈ ℝ`, the function
  `t ↦ 1[t > a] e^{zt}` is integrable on `ℝ` with integral `−e^{za}/z`
  (`integral_exp_mul_complex_Ioi`).
* `integrable_and_integral_orthant_exp_comp_symm`. Let `A : ℝ^{ι₁ ⊕ ι₂} ≃ ℝ^n` be a linear
  isomorphism, `a_α ∈ ℝ` and `z_α ∈ ℂ` with `Re z_α < 0` for `α ∈ ι₁`, and `θ` integrable on
  `ℝ^{ι₂}`. For `Y ∈ ℝ^n` with coordinates `s = A⁻¹ Y` put
  `Θ(Y) = ∏_α 1[s_α > a_α] e^{z_α s_α} · θ(s|_{ι₂})`. Then `Θ` is integrable and

  `∫ Θ = vol(P) · ∏_α (−e^{z_α a_α} / z_α) · ∫ θ`.

  It combines three of the previous statements: `integrable_and_integral_sum_pi_prod` for the
  product of the half-line factors and `θ`, `integrable_and_integral_comp_linearEquiv_symm` for
  the change of variables by `A`, and `integrable_and_integral_indicator_Ioi_cexp` for each
  half-line integral.
* `measurable_orthant_exp_comp_symm`: the function `Θ` is measurable when `θ` is.
