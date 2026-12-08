# Invariance of fundamental-cone integrals under the norm-one torus

Module `Langlands.Global.Hecke.MixedSpaceTorus`, namespace `Langlands.Global.Hecke`.

Let `V = mixedSpace K` be the mixed space `ℝ^{r₁} × ℂ^{r₂}` of a number field `K`, with Lebesgue
measure, norm `N = mixedEmbedding.norm` and Mathlib's fundamental cone `C = fundamentalCone K`
for the action of the units `(𝓞 K)ˣ` by multiplication (`u • x = mixedEmbedding K u * x`). For a
unit-invariant function `h`, the integral `∫_C h` is a "per fundamental domain" integral, and it
is invariant under multiplication by any point `t` of norm one. This is used to show that the
Mellin integral of an archimedean character over the first dyadic shell of `C` vanishes when the
character is nontrivial on the norm-one elements of `V`.

## Provenance

Internal. Invariance of the integral over a fundamental domain under a measure-preserving map
commuting with the group action is standard; here it is derived from the unfolding identity
`hasSum_setIntegral_unit_smul` of `Langlands.Global.Hecke.MixedSpaceUnfolding`.

## Main results

- `measurePreserving_mul_of_norm_eq_one`: for `N t = 1`, `x ↦ t * x` preserves Lebesgue measure
  (from `map_mulL_volume`).
- `measurableEmbedding_mul`: for `N t ≠ 0`, `x ↦ t * x` is a measurable embedding.
- `unit_smul_mul_comm`: `u • (t * x) = t * (u • x)`.
- `setIntegral_fundamentalCone_comp_mul`: let `h : V → E` (`E` a real normed space) satisfy
  `h (u • x) = h x` for every unit `u` and every `x`, and let `N t = 1`. If `h` and
  `x ↦ h (t * x)` are integrable on `C`, then
  `∫ x in C, h (t * x) = ∫ x in C, h x`.
- `setIntegral_fundamentalCone_eq_zero_of_comp_mul`: for `h : V → ℂ` unit-invariant and
  integrable on `C`, `N t = 1`, and `h (t * x) = c * h x` for every `x` with `c ≠ 1`,
  `∫ x in C, h x = 0`.

## Implemented proof

Write `w = torsionOrder K`, `I₁ = ∫_C h (t * ·)`, `I₂ = ∫_C h`, `s = t⁻¹` (so `s * t = 1`,
by `mul_inv_cancel_of_norm_ne_zero`). Multiplication by `t` is measure preserving and a
measurable embedding, so integrals and integrability transfer along it.

1. With `Ψ y = 1_C(s * y) • h y` we have `Ψ (t * z) = 1_C(z) h (t * z)`, so `Ψ` is integrable and
   `∫ Ψ = I₁`. `hasSum_setIntegral_unit_smul` gives
   `∑_u ∫_C Ψ (u • x) = w • I₁`.
2. With `Θ y = 1_C(t * y) h (t * y)`, `Θ` is integrable and `∫ Θ = I₂`, so
   `∑_u ∫_C Θ (u • x) = w • I₂`; reindexing along `u ↦ u⁻¹` (`Equiv.hasSum_iff`) gives
   `∑_u ∫_C Θ (u⁻¹ • x) = w • I₂`.
3. The terms agree: for a unit `u`, let `F = 1_C · (x ↦ Ψ (u • x))`. The map
   `x ↦ t * (u⁻¹ • x)` is measure preserving (a composition of two such maps), so
   `∫ F = ∫ F (t * (u⁻¹ • x)) dx`. Since `s * (u • (t * (u⁻¹ • x))) = x` (`unit_smul_mul_comm`,
   `smul_inv_smul`) and `h` is unit invariant, `F (t * (u⁻¹ • x))` equals
   `1_C(x) · 1_C(t * (u⁻¹ • x)) · h (t * (u⁻¹ • x))`, which is the integrand of
   `∫_C Θ (u⁻¹ • x)` extended by zero; a case analysis on the two memberships checks this.
4. By uniqueness of sums, `w • I₁ = w • I₂`, and `w ≠ 0` (`Units.torsionOrder_ne_zero`).

For the corollary, `h (t * ·) = c h` is integrable on `C`, and the invariance gives
`c I₂ = I₂`, so `(c - 1) I₂ = 0` and `I₂ = 0`.
