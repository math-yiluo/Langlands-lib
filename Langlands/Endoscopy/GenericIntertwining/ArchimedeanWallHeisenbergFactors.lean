import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergTorus

/-! # Two compact factorizations on the reflected Heisenberg chart -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg

open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealSwapLandingRankOne
open Set
open scoped ComplexConjugate Real

local instance : Algebra.IsQuadraticExtension ℝ ℂ := ⟨Complex.finrank_real_complex⟩
local notation "U₃" => SU21.group ℝ ℂ
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℂ
local notation "W₃" => SU21.w ℝ ℂ
local notation "r₂" => ((Real.sqrt 2 / 2 : ℝ) : ℂ)

variable {x : ℂ × ℝ}

/-- First diagonal entry of the phase times the split factor. -/
def torusScalar (x : ℂ × ℝ) : ℂ := expMode (-1) (x.2 - π / 2) * (Real.exp (logScale x) : ℂ)

private theorem logScale_exp (hx : x.2 ∈ Ioo 0 π) :
    Real.exp (logScale x) = (1 + ‖x.1‖ ^ 2) / Real.sin x.2 := by
  rw [logScale, Real.exp_sub, Real.exp_log (by positivity), Real.exp_log (sin_pos_of_mem_Ioo hx)]

theorem torusScalar_eq (hx : x.2 ∈ Ioo 0 π) :
    torusScalar x = 1 + (‖x.1‖ : ℂ) ^ 2 + Complex.I * center x := by
  have hs := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hx).ne'
  have hp (θ : ℝ) : expMode (-1) (θ - π / 2) = Real.sin θ + (Real.cos θ : ℂ) * Complex.I := by
    rw [expMode, Int.cast_neg, Int.cast_one, neg_one_mul, Complex.exp_mul_I,
      Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Real.cos_sub_pi_div_two, Real.sin_sub_pi_div_two, Complex.ofReal_neg, neg_neg]
  rw [torusScalar, hp, logScale_exp hx, center, cotan]
  simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_one]
  field_simp

private theorem scaled_mode (hx : x.2 ∈ Ioo 0 π) (m : ℤ) :
    2 * (Real.sin x.2 : ℂ) * expMode m (x.2 - π / 2) / ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ) *
      torusScalar x = 2 * expMode (m + -1) (x.2 - π / 2) := by
  have hs := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hx).ne'
  have hr : ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  rw [torusScalar, logScale_exp hx, Complex.ofReal_div, ← expMode_add, Pi.mul_apply]
  field_simp

theorem entry_torusScalar (hx : x.2 ∈ Ioo 0 π) : entry x * torusScalar x = 2 := by
  change 2 * (Real.sin x.2 : ℂ) * expMode 1 (x.2 - π / 2) / ((1 + ‖x.1‖ ^ 2 : ℝ) : ℂ) * _ = _
  rw [scaled_mode hx, add_neg_cancel, expMode_zero_left, mul_one]

theorem conj_entry_torusScalar (hx : x.2 ∈ Ioo 0 π) :
    conj (entry x * x.1) * torusScalar x = (coordinates reflection x).1 := by
  rw [map_mul, mul_right_comm, entry_conj, scaled_mode hx, show (-1 : ℤ) + -1 = -2 by decide]
  rw [coordinates, Prod.fst, Complex.real_smul, reflection_apply, Complex.ofReal_ofNat, mul_assoc]

private theorem plane_norm (x : ℂ × ℝ) : ‖(coordinates reflection x).1‖ ^ 2 / 4 = ‖x.1‖ ^ 2 := by
  change ‖(2 : ℝ) • reflection x.2 x.1‖ ^ 2 / 4 = _
  rw [norm_smul, LinearIsometryEquiv.norm_map, Real.norm_of_nonneg (by norm_num)]
  ring

theorem chart_column (hx : x.2 ∈ Ioo 0 π) (i : Fin 3) :
    (((lowerMatrix (coordinates reflection x))⁻¹).val : Mat₃) i 0 =
      ((compactBlock (chart x) * phaseMatrix (x.2 - π / 2) * splitMatrix (logScale x)).val : Mat₃) i 0 := by
  rw [lowerMatrix_column, column_torus, compactBlock_val, chart_val, plane_norm]
  have he := entry_torusScalar hx
  fin_cases i
  · change 1 = (1 + (entry x - 1)) / 2 * torusScalar x
    linear_combination -he / 2
  · change -r₂ * (coordinates reflection x).1 = r₂ * (-conj (entry x * x.1)) * torusScalar x
    rw [← conj_entry_torusScalar hx]
    ring
  · change ((‖x.1‖ ^ 2 : ℝ) : ℂ) + Complex.I * center x = (1 - (entry x - 1)) / 2 * torusScalar x
    rw [Complex.ofReal_pow]
    linear_combination he / 2 - torusScalar_eq hx

/-- The forward kernel uses the inverse of the lower representative. -/
theorem lower_factor (hx : x.2 ∈ Ioo 0 π) :
    ∃ y, (lowerMatrix (coordinates reflection x))⁻¹ =
      compactBlock (chart x) * phaseMatrix (x.2 - π / 2) * splitMatrix (logScale x) * upperMatrix y := by
  obtain ⟨b,c,h⟩ := factor_of_column _ _ (chart_column hx)
  obtain ⟨y,hy⟩ := exists_upperMatrix b c
  exact ⟨y,by rw [hy, h]⟩

/-- The returning kernel has the same compact factors and the opposite logarithmic split step. -/
theorem upper_factor (hx : x.2 ∈ Ioo 0 π) :
    ∃ y, (upperMatrix (coordinates reflection x))⁻¹ =
      compactBlock (chart x) * phaseMatrix (x.2 - π / 2) * splitMatrix (-logScale x) * lowerMatrix y := by
  have h₁ (y : ℂ × ℝ) : MulAut.conj W₃ (lowerMatrix y) = upperMatrix y := by
    rw [MulAut.conj_apply, lowerMatrix, ← mul_assoc, ← mul_assoc,
      show W₃ * W₃ = 1 from inv_mul_cancel W₃, one_mul, mul_inv_cancel_right]
  have h₂ (y : ℂ × ℝ) : MulAut.conj W₃ (upperMatrix y) = lowerMatrix y := rfl
  have h₃ : MulAut.conj W₃ (compactBlock (chart x)) = compactBlock (chart x) := by
    rw [MulAut.conj_apply, compactBlock_commute, mul_inv_cancel_right]
  have h₄ (δ : ℝ) : MulAut.conj W₃ (phaseMatrix δ) = phaseMatrix δ := by
    rw [MulAut.conj_apply, w_phaseMatrix, mul_inv_cancel_right]
  have h₅ (s : ℝ) : MulAut.conj W₃ (splitMatrix s) = splitMatrix (-s) := by
    rw [MulAut.conj_apply, w_splitMatrix, mul_inv_cancel_right]
  obtain ⟨y,hy⟩ := lower_factor hx
  refine ⟨y, ?_⟩
  simpa only [map_mul, map_inv, h₁, h₂, h₃, h₄, h₅] using congrArg (MulAut.conj W₃) hy

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.Heisenberg
