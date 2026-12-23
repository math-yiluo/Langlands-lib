import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Tactic.Ring

/-! # Radial integration of a transverse derivative on the two sheets -/

noncomputable section

open MeasureTheory
open scoped ContDiff Real

namespace Langlands.Endoscopy.EllipticSL2.RealSheets

/-- The two sheet heights are `± height b r`. -/
def height (b r : ℝ) : ℝ := Real.sqrt (r ^ 2 + b ^ 2)

/-- Radial integrand of the sheet difference of a derivative. -/
def radial (H : ℝ → ℂ) (b r : ℝ) : ℂ :=
  (height b r)⁻¹ • (deriv H (height b r) - deriv H (-height b r))

variable {b : ℝ} {H : ℝ → ℂ}

lemma height_deriv (hb : b ≠ 0) (r : ℝ) :
    HasDerivAt (height b) (r * (height b r)⁻¹) r := by
  have h := (((hasDerivAt_id' r).pow 2).add_const (b ^ 2)).sqrt
    (ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero hb)))
  convert h using 1
  · rfl
  · simp [height]
    ring

theorem radial_deriv (hb : b ≠ 0) (hf : ContDiff ℝ ∞ H) (r : ℝ) :
    deriv (fun x => H (height b x) + H (-height b x)) r = r • radial H b r := by
  have hd := hf.differentiable (by simp)
  have h := (((hd (height b r)).hasDerivAt.scomp r (height_deriv hb r)).add
    ((hd (-height b r)).hasDerivAt.scomp r (height_deriv hb r).neg)).deriv
  rw [show (fun x => H (height b x) + H (-height b x)) =
    (fun x => H (height b x)) + (fun x => H (-height b x)) from rfl]
  exact h.trans (by rw [neg_smul, ← sub_eq_add_neg, ← smul_sub, mul_smul]; rfl)

private theorem radial_compact (b : ℝ) (hc : HasCompactSupport H) :
    HasCompactSupport (fun r => H (height b r) + H (-height b r)) := by
  obtain ⟨R,hR⟩ := hc.isBounded.exists_norm_le
  refine HasCompactSupport.intro (isCompact_Icc (a := -R) (b := R)) ?_
  intro r hr
  have h : R < height b r := by
    have hr' : R < |r| := lt_of_not_ge fun h => hr (abs_le.mp h)
    exact lt_of_lt_of_le hr' (Real.le_sqrt_of_sq_le (by rw [sq_abs]; exact le_add_of_nonneg_right (sq_nonneg _)))
  have he (w : ℝ) (hw : R < |w|) : H w = 0 := by
    apply image_eq_zero_of_notMem_tsupport
    exact fun hx => hw.not_ge (by simpa using hR w hx)
  have h' := h.trans_le (le_abs_self _)
  rw [he _ h', he (-height b r) (by rwa [abs_neg]), add_zero]

theorem radial_integral (hb : b ≠ 0) (hf : ContDiff ℝ ∞ H) (hc : HasCompactSupport H) :
    (∫ x : ℝ × ℝ, radial H b (Real.sqrt (x.1 ^ 2 + x.2 ^ 2))) =
      -(2 * (π : ℂ) * (H b + H (-b))) := by
  have hs : ContDiff ℝ 1 (height b) := by
    unfold height
    exact (by fun_prop : ContDiff ℝ 1 (fun r : ℝ => r ^ 2 + b ^ 2)).sqrt
      fun r => ne_of_gt (add_pos_of_nonneg_of_pos (sq_nonneg r) (sq_pos_of_ne_zero hb))
  have ht : ContDiff ℝ 1 (fun r => H (height b r) + H (-height b r)) :=
    ((hf.of_le (by simp)).comp hs).add ((hf.of_le (by simp)).comp hs.neg)
  have hi := HasCompactSupport.integral_Ioi_deriv_eq ht (radial_compact b hc) 0
  simp only [radial_deriv hb hf] at hi
  have h0 : H (height b 0) + H (-height b 0) = H b + H (-b) := by
    simp only [height, zero_pow (by decide : 2 ≠ 0), zero_add, Real.sqrt_sq_eq_abs]
    rcases lt_or_gt_of_ne hb with h | h
    · rw [abs_of_neg h, neg_neg, add_comm]
    · rw [abs_of_pos h]
  rw [h0] at hi
  have hnorm (z : ℂ) : Real.sqrt (z.re ^ 2 + z.im ^ 2) = ‖z‖ := by
    simp [Complex.norm_def, Complex.normSq_apply, sq]
  rw [← Complex.volume_preserving_equiv_real_prod.integral_comp
    Complex.measurableEquivRealProd.measurableEmbedding]
  change (∫ z : ℂ, radial H b (Real.sqrt (z.re ^ 2 + z.im ^ 2))) = _
  simp_rw [hnorm]
  rw [integral_fun_norm_addHaar (volume : Measure ℂ) (radial H b)]
  simp only [Complex.finrank_real_complex, Nat.reduceSub, pow_one, hi]
  have hπ : volume.real (Metric.ball (0 : ℂ) 1) = π := by
    simp [Measure.real, NNReal.coe_real_pi]
  rw [hπ, Complex.real_smul, two_smul]
  ring

end Langlands.Endoscopy.EllipticSL2.RealSheets
