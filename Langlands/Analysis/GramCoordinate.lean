import Langlands.Analysis.VerticalLineShiftSimplePoles
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Analysis.Meromorphic.Basic

/-! # The two-block contour shift in Gram coordinates -/

noncomputable section

open Complex Filter MeasureTheory Set
open scoped ComplexConjugate Topology
set_option autoImplicit false

namespace Langlands.Analysis


/-- The conjugated scalar on a vertical line in the Fourier coordinate of
one relative simple root. The input includes the contour weight. -/
def blockSwapGramLineValue (f : ℂ → ℂ) (a : ℝ) (x : Fin 1 → ℝ) : ℂ :=
  conj (f ((a : ℂ) + ((2 * Real.pi * x 0 : ℝ) : ℂ) * I))

theorem integral_blockSwapGramLineValue (f : ℂ → ℂ) (a : ℝ) :
    ∫ x, blockSwapGramLineValue f a x =
      conj (((2 * Real.pi : ℂ)⁻¹) * verticalLineIntegral f a) := by
  let g (t : ℝ) := f ((a : ℂ) + (t : ℂ) * I)
  have he : (∫ x : Fin 1 → ℝ, g (2 * Real.pi * x 0)) =
      (∫ x : ℝ, g (2 * Real.pi * x)) :=
    (volume_preserving_funUnique (Fin 1) ℝ).integral_comp' (fun x => g (2 * Real.pi * x))
  change (∫ x : Fin 1 → ℝ, conj (g (2 * Real.pi * x 0))) = _
  rw [integral_conj, he, Measure.integral_comp_mul_left g, abs_of_pos (by positivity),
    Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_mul]
  norm_num [verticalLineIntegral, g]

variable {f M W : ℂ → ℂ} {a : ℝ}

/-- Quadratic decay of the weight suffices on a line where the meromorphic scalar is bounded. -/
theorem integrable_blockSwapGramLineValue (hM : Meromorphic M)
    {B : ℝ} (hb : ∀ z : ℂ, z.re = a → ‖M z‖ ≤ B) (hW : Continuous W)
    {C : ℝ} (hC : 0 ≤ C) (hdec : ∀ z : ℂ, z.re ∈ Icc a a →
      (1 + |z.im|) ^ 2 * ‖W z‖ ≤ C) : Integrable (blockSwapGramLineValue (W * M) a) := by
  let z (t : ℝ) := (a : ℂ) + (t : ℂ) * I
  have hz (t : ℝ) : (z t).re = a := by simp [z]
  let g (t : ℝ) := conj ((W * M) (z t))
  have hi : Integrable g := by
    have hint : Integrable (fun t : ℝ => (1 + ‖t‖) ^ (-(2 : ℝ))) volume :=
      integrable_one_add_norm (by simp)
    have hm : Measurable g := continuous_conj.measurable.comp
      ((hW.measurable.mul hM.measurable).comp (show Continuous z by unfold z; fun_prop).measurable)
    apply (hint.const_mul (C * B)).mono' hm.aestronglyMeasurable
    filter_upwards with t
    have h₁ : (1 + |t|) ^ 2 * ‖W (z t)‖ ≤ C := by
      simpa [z] using hdec (z t) (by simp [hz])
    have h₂ : ‖g t‖ ≤ C * B / (1 + |t|) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      simp only [g, norm_conj, Pi.mul_apply, norm_mul]
      rw [mul_comm, ← mul_assoc]
      exact mul_le_mul h₁ (hb _ (hz t)) (norm_nonneg _) hC
    simpa [Real.norm_eq_abs, Real.rpow_neg (by positivity : 0 ≤ 1 + |t|),
      Real.rpow_natCast, div_eq_mul_inv] using h₂
  exact (volume_preserving_funUnique (Fin 1) ℝ).integrable_comp_of_integrable
    (hi.comp_mul_left' (by positivity : 2 * Real.pi ≠ 0))

/-- A vertical shift with residue term `2πi W(1) R` in Gram coordinates. -/
theorem gramLine_shift_of_integral {R : ℂ}
    (hshift : I * verticalLineIntegral (W * f) a - I * verticalLineIntegral (W * M) 0 =
      (2 * Real.pi : ℂ) * I * (W 1 * R)) :
    (∫ x, blockSwapGramLineValue (W * f) a x) =
        (∫ x, blockSwapGramLineValue (W * M) 0 x) + conj (W 1 * R) := by
  have hsub : verticalLineIntegral (W * f) a - verticalLineIntegral (W * M) 0 =
      (2 * Real.pi : ℂ) * (W 1 * R) := by
    apply mul_left_cancel₀ I_ne_zero
    rw [mul_sub, mul_left_comm, ← mul_assoc]
    exact hshift
  rw [integral_blockSwapGramLineValue, integral_blockSwapGramLineValue, ← map_add]
  apply congrArg (conj : ℂ → ℂ)
  rw [← sub_eq_iff_eq_add', ← mul_sub, hsub, inv_mul_cancel_left₀]
  exact mul_ne_zero (by norm_num) (ofReal_ne_zero.mpr Real.pi_ne_zero)

end Langlands.Analysis
