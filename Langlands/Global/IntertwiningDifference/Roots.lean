import Langlands.Global.IntertwiningDifference.Translation
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Rescaled translation polynomials, twists and products -/

noncomputable section

open Polynomial

set_option autoImplicit false

namespace Langlands.Global

variable {Γ : Type*} [Group Γ]

/-- Multiplying by a function `χ` with `χ(tᵏ g) = hᵏ χ(g)`, `h ≠ 0`, rescales the roots by `h`:
if `D(a⁻¹ X)` annihilates `Ψ`, then `D((a h)⁻¹ X)` annihilates `χ Ψ`. -/
theorem aeval_comp_leftTranslationEnd_mul_eq_zero (t : Γ) (D : ℂ[X]) {a h : ℂ} (hh : h ≠ 0)
    {χ Ψ : Γ → ℂ} (hχ : ∀ k g, χ (t ^ k * g) = h ^ k * χ g)
    (hΨ : aeval (leftTranslationEnd t) (D.comp (C a⁻¹ * X)) Ψ = 0) :
    aeval (leftTranslationEnd t) (D.comp (C (a * h)⁻¹ * X)) (fun g => χ g * Ψ g) = 0 := by
  funext y
  have hy := congrFun hΨ y
  rw [aeval_comp_leftTranslationEnd_apply, Pi.zero_apply] at hy ⊢
  rw [← mul_zero (χ y), ← hy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hχ, mul_inv, mul_pow]
  have hk : h⁻¹ ^ k * h ^ k = 1 := by rw [← mul_pow, inv_mul_cancel₀ hh, one_pow]
  linear_combination (D.coeff k * a⁻¹ ^ k * χ y * Ψ (t ^ k * y)) * hk

/-- For a complex polynomial `D ≠ 0` and `b ≠ 0`, the product `∏_{r ∈ roots D} (X - b r)`
annihilates whatever the rescaled polynomial `D(b⁻¹ X)` annihilates: the latter is a nonzero
constant multiple of the former. -/
theorem aeval_prod_roots_eq_zero_of_comp (t : Γ) {D : ℂ[X]} (hD : D ≠ 0) {b : ℂ} (hb : b ≠ 0)
    {Ψ : Γ → ℂ} (hΨ : aeval (leftTranslationEnd t) (D.comp (C b⁻¹ * X)) Ψ = 0) :
    aeval (leftTranslationEnd t) (D.roots.map fun r => X - C (b * r)).prod Ψ = 0 := by
  have hsplit := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (p := D))
  have hcomp : D.comp (C b⁻¹ * X) =
      C (D.leadingCoeff * b⁻¹ ^ (Multiset.card D.roots)) *
        (D.roots.map fun r => X - C (b * r)).prod := by
    conv_lhs => rw [← hsplit]
    rw [mul_comp, C_comp, multiset_prod_comp, Multiset.map_map]
    have hfac : ∀ r : ℂ, ((fun p : ℂ[X] => p.comp (C b⁻¹ * X)) ∘ fun a => X - C a) r =
        C b⁻¹ * (X - C (b * r)) := by
      intro r
      simp only [Function.comp_apply, sub_comp, X_comp, C_comp]
      rw [mul_sub, ← C_mul, inv_mul_cancel_left₀ hb]
    rw [Multiset.map_congr rfl fun r _ => hfac r, Multiset.prod_map_mul, Multiset.map_const',
      Multiset.prod_replicate, ← C_pow, C_mul, mul_assoc]
  rw [hcomp, map_mul, aeval_C, Module.End.mul_apply, Module.algebraMap_end_apply] at hΨ
  have hc : D.leadingCoeff * b⁻¹ ^ (Multiset.card D.roots) ≠ 0 :=
    mul_ne_zero (leadingCoeff_ne_zero.mpr hD) (pow_ne_zero _ (inv_ne_zero hb))
  exact (smul_eq_zero.mp hΨ).resolve_left hc

/-- Products of annihilating translation polynomials annihilate sums. -/
theorem aeval_prod_sum_eq_zero (t : Γ) {ι : Type*} (s : Finset ι) (D : ι → ℂ[X])
    (Φ : ι → Γ → ℂ) (h : ∀ i ∈ s, aeval (leftTranslationEnd t) (D i) (Φ i) = 0) :
    aeval (leftTranslationEnd t) (∏ i ∈ s, D i) (∑ i ∈ s, Φ i) = 0 := by
  classical
  rw [map_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Finset.mul_prod_erase s D hi, mul_comm, map_mul, Module.End.mul_apply, h i hi, map_zero]

end Langlands.Global
