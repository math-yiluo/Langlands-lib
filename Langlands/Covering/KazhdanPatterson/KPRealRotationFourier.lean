import Langlands.Covering.KazhdanPatterson.KPRealHalfAngleModes
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.MeasureTheory.Group.Integral

/-! # Fourier coefficients for the real double rotation circle -/

noncomputable section

open MeasureTheory
open scoped Real

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

/-- The double rotation circle uses angle period `4π`. -/
abbrev KPRealRotationCircle := AddCircle (4 * π)

instance : Fact (0 < (4 : ℝ) * π) := ⟨mul_pos (by norm_num) Real.pi_pos⟩

local notation "R" => KPRealRotationCircle

/-- Translate a continuous amplitude by an angle on the double rotation circle. -/
def kpRealRotationTranslate (a : R) (F : C(R, ℂ)) : C(R, ℂ) :=
  F.comp ⟨fun x ↦ a + x, continuous_const.add continuous_id⟩

@[simp] theorem kpRealRotationTranslate_apply (a : R) (F : C(R, ℂ)) (x : R) :
    kpRealRotationTranslate a F x = F (a + x) := rfl

/-- The Fourier coefficient as a continuous functional for the supremum norm. -/
def kpRealRotationFourierCoeff (j : ℤ) : C(R, ℂ) →L[ℂ] ℂ := by
  let L : C(R, ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun F ↦ fourierCoeff F j
      map_add' := fun F G ↦ congrFun (fourierCoeff.add
        (F.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace F))
        (G.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace G))) j
      map_smul' := fun c F ↦ fourierCoeff.const_smul F c j }
  refine L.mkContinuous 1 fun F ↦ ?_
  change ‖fourierCoeff F j‖ ≤ 1 * ‖F‖
  rw [one_mul, fourierCoeff]
  have h := norm_integral_le_of_norm_le_const
    (μ := AddCircle.haarAddCircle (T := 4 * π))
    (f := fun x : R ↦ fourier (-j) x • F x) (C := ‖F‖)
    (Filter.Eventually.of_forall fun x ↦ by
      simpa only [norm_smul, fourier_apply, Circle.norm_coe, one_mul] using F.norm_coe_le_norm x)
  simpa using h

theorem kpRealRotationFourierCoeff_apply (j : ℤ) (F : C(R, ℂ)) :
    kpRealRotationFourierCoeff j F = fourierCoeff F j := rfl

private theorem rotation_fourier_add (j : ℤ) (a x : R) :
    fourier j (a + x) = fourier j a * fourier j x := by
  simp only [fourier_apply, zsmul_add, AddCircle.toCircle_add, Circle.coe_mul]

theorem kpRealRotationFourierCoeff_translate (j : ℤ) (a : R) (F : C(R, ℂ)) :
    kpRealRotationFourierCoeff j (kpRealRotationTranslate a F) =
      fourier j a * kpRealRotationFourierCoeff j F := by
  let g : R → ℂ := fun x ↦ fourier (-j) x • F x
  have hphase : fourier j a * fourier (-j) a = 1 := by
    rw [← fourier_add, add_neg_cancel]
    exact fourier_zero
  simp only [kpRealRotationFourierCoeff_apply, fourierCoeff, kpRealRotationTranslate_apply]
  change (∫ x, fourier (-j) x • F (a + x) ∂AddCircle.haarAddCircle) =
    fourier j a * ∫ x, g x ∂AddCircle.haarAddCircle
  rw [← integral_add_left_eq_self (μ := AddCircle.haarAddCircle) g a, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with x
  simp only [g, rotation_fourier_add, smul_eq_mul, ← mul_assoc, hphase, one_mul]

/-- Odd Fourier indices on the double circle are the real half-integer modes. -/
theorem fourier_kpRealRotationCircle_odd (j : ℤ) (θ : ℝ) :
    fourier (2 * j + 1) (θ : R) = kpRealHalfAngleMode j θ := by
  rw [fourier_coe_apply, kpRealHalfAngleMode]
  congr 1
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast
  field_simp [hπ]
  ring

private theorem fourier_kpRealRotationCircle_even_at_two_pi (j : ℤ) :
    fourier (2 * j) ((2 * π : ℝ) : R) = 1 := by
  rw [fourier_coe_apply]
  have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have h : 2 * (π : ℂ) * Complex.I * ((2 * j : ℤ) : ℂ) * ((2 * π : ℝ) : ℂ) /
      ((4 * π : ℝ) : ℂ) = j * (2 * (π : ℂ) * Complex.I) := by
    push_cast
    field_simp [hπ]
    ring
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

/-- An amplitude that changes sign under the shift by `2π` has zero even
    Fourier coefficients. -/
theorem kpRealRotationFourierCoeff_even_eq_zero (j : ℤ) {F : C(R, ℂ)}
    (hF : kpRealRotationTranslate ((2 * π : ℝ) : R) F = -F) :
    kpRealRotationFourierCoeff (2 * j) F = 0 := by
  have h := kpRealRotationFourierCoeff_translate (2 * j) ((2 * π : ℝ) : R) F
  rw [hF, map_neg, fourier_kpRealRotationCircle_even_at_two_pi, one_mul] at h
  linear_combination -(1 / 2 : ℂ) * h

theorem kpRealRotation_ext_of_fourierCoeff {F G : C(R, ℂ)}
    (h : ∀ j, kpRealRotationFourierCoeff j F = kpRealRotationFourierCoeff j G) : F = G := by
  have hz : fourierCoeff (F - G) = 0 := by
    funext j
    rw [← kpRealRotationFourierCoeff_apply, map_sub, h, sub_self]
    rfl
  have hs : HasSum (fun _ : ℤ ↦ (0 : C(R, ℂ))) (F - G) := by
    have hsum : Summable (fourierCoeff (F - G)) := by rw [hz]; exact summable_zero
    have hseries := hasSum_fourier_series_of_summable hsum
    rw [hz] at hseries
    simpa only [Pi.zero_apply, zero_smul] using hseries
  exact sub_eq_zero.mp (hs.unique hasSum_zero)

end Langlands.KazhdanPatterson
