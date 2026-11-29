import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! # Logarithmic weights from small negative powers -/

namespace Langlands.HarmonicAnalysis.UnitConjugation

open MeasureTheory Set
open scoped ENNReal

private theorem exists_logPower_bound (m : ℕ) (B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ x ∈ Icc 0 B,
      (1 + |Real.log x|) ^ m ≤ L * (1 + x ^ (-ε)) := by
  let α : ℝ := ε / ((m : ℝ) + 1)
  have hα : 0 < α := by dsimp [α]; positivity
  let L : ℝ := (1 + α⁻¹) ^ m + (1 + |Real.log B|) ^ m + 1
  have hL : 0 ≤ L := by dsimp [L]; positivity
  refine ⟨L, hL, fun x hx => ?_⟩
  obtain ⟨hx0, hxB⟩ := hx
  have hpow : 0 ≤ x ^ (-ε) := Real.rpow_nonneg hx0 _
  have hL1 : 1 ≤ L := le_add_of_nonneg_left (by positivity)
  have hscale : L ≤ L * (1 + x ^ (-ε)) := le_mul_of_one_le_right hL (by linarith)
  rcases hx0.eq_or_lt with rfl | hx
  · simp only [Real.log_zero, abs_zero, add_zero, one_pow]
    exact hL1.trans hscale
  by_cases hx1 : x ≤ 1
  · let y := x ^ (-α)
    have hy : 1 ≤ y :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx1 (neg_nonpos.mpr hα.le)
    have hlog : α * |Real.log x| = Real.log y := by
      rw [abs_of_nonpos (Real.log_nonpos hx.le hx1), Real.log_rpow hx, neg_mul, mul_neg]
    have hlogle : |Real.log x| ≤ α⁻¹ * y := by
      apply (le_inv_mul_iff₀ hα).2
      exact hlog.trans_le ((Real.log_le_sub_one_of_pos (zero_lt_one.trans_le hy)).trans (by linarith))
    have hbase : 1 + |Real.log x| ≤ (1 + α⁻¹) * y := by
      rw [add_mul, one_mul]
      exact add_le_add hy hlogle
    have hyPow : y ^ m ≤ x ^ (-ε) := calc
      y ^ m ≤ y ^ (m + 1) := pow_le_pow_right₀ hy (Nat.le_succ m)
      _ = x ^ (-ε) := by
        dsimp only [y]
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx.le]
        dsimp only [α]
        rw [neg_mul, Nat.cast_add, Nat.cast_one, div_mul_cancel₀ _ (by positivity)]
    calc
      _ ≤ ((1 + α⁻¹) * y) ^ m := pow_le_pow_left₀ (by positivity) hbase _
      _ = (1 + α⁻¹) ^ m * y ^ m := mul_pow _ _ _
      _ ≤ L * (1 + x ^ (-ε)) := by
        apply mul_le_mul
        · exact (le_add_of_nonneg_right (by positivity)).trans
            (le_add_of_nonneg_right zero_le_one)
        · linarith
        · positivity
        · exact hL
  · have hx1' := le_of_not_ge hx1
    have hlog : |Real.log x| ≤ |Real.log B| := by
      rw [abs_of_nonneg (Real.log_nonneg hx1'), abs_of_nonneg (Real.log_nonneg (hx1'.trans hxB))]
      exact Real.log_le_log hx hxB
    calc
      _ ≤ (1 + |Real.log B|) ^ m := pow_le_pow_left₀ (by positivity) (by linarith) _
      _ ≤ L := (le_add_of_nonneg_left (by positivity)).trans
        (le_add_of_nonneg_right zero_le_one)
      _ ≤ L * (1 + x ^ (-ε)) := hscale

/-- On a finite-measure set where the parameter is bounded and nonnegative,
integrability of a negative power implies integrability of every power of
one plus the absolute logarithm. -/
theorem integrableOn_logPower_of_negativePower
    {C : Type*} [MeasurableSpace C] (μ : Measure C) {K : Set C} (hK : MeasurableSet K)
    (hfinite : μ K ≠ ∞) {δ : C → ℝ} (hδ : Measurable δ)
    {B ε : ℝ} (hB : ∀ y ∈ K, δ y ∈ Icc 0 B) (hε : 0 < ε)
    (hi : IntegrableOn (fun y => δ y ^ (-ε)) K μ) (m : ℕ) :
    IntegrableOn (fun y => (1 + |Real.log (δ y)|) ^ m) K μ := by
  obtain ⟨L, _, hL⟩ := exists_logPower_bound m B hε
  have hconst : IntegrableOn (fun _ : C => (1 : ℝ)) K μ := integrableOn_const hfinite
  have hmajorant := (hconst.add hi).const_mul L
  have hlog : Measurable (fun y => |Real.log (δ y)|) := by
    simpa only [Real.norm_eq_abs, Function.comp_apply] using (Real.measurable_log.comp hδ).norm
  apply hmajorant.mono_nonneg
  · exact ((measurable_const.add hlog).pow_const m).aestronglyMeasurable
  · exact ae_of_all _ fun _ => by positivity
  · filter_upwards [ae_restrict_mem hK] with y hy
    exact hL _ (hB y hy)

end Langlands.HarmonicAnalysis.UnitConjugation
