import Langlands.Global.PositiveRealTorusLog
import Langlands.Global.AdelicInducedInnerProductGramCoordinateProof
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! # The power change of variables for Haar integration on the positive reals -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory Global PositiveRealTorus
open scoped NNReal

/-- Logarithmic coordinate of the positive determinant norm. -/
def kpSplitLog : ℝ≥0ˣ ≃ₜ ℝ where
  toFun t := Real.log ((t : ℝ≥0) : ℝ)
  invFun := expUnit
  left_inv := expUnit_log
  right_inv := log_expUnit
  continuous_toFun := (NNReal.continuous_coe.comp Units.continuous_val).log
    (fun t => NNReal.coe_ne_zero.mpr t.ne_zero)
  continuous_invFun := continuous_expUnit

theorem kpSplitLog_mul (x y : ℝ≥0ˣ) : kpSplitLog (x * y) = kpSplitLog x + kpSplitLog y := by
  change Real.log (((x * y : ℝ≥0ˣ) : ℝ≥0) : ℝ) = _
  rw [Units.val_mul, NNReal.coe_mul, Real.log_mul (NNReal.coe_ne_zero.mpr x.ne_zero)
    (NNReal.coe_ne_zero.mpr y.ne_zero)]
  rfl

theorem kpSplitLog_pow (n : ℕ) (t : ℝ≥0ˣ) : kpSplitLog (t ^ n) = (n : ℝ) • kpSplitLog t := by
  change Real.log (((t ^ n : ℝ≥0ˣ) : ℝ≥0) : ℝ) = _
  rw [Units.val_pow_eq_pow_val, NNReal.coe_pow, Real.log_pow, smul_eq_mul]
  rfl

variable [MeasurableSpace ℝ≥0ˣ] [BorelSpace ℝ≥0ˣ] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem kpSplitIntegral_pow (n : ℕ) (f : ℝ≥0ˣ → F) :
    (∫ t, f (t ^ n) ∂α) = (n : ℝ)⁻¹ • ∫ t, f t ∂α := by
  have : (α.map kpSplitLog).IsAddHaarMeasure :=
    InducedInnerProductGram.isAddHaarMeasure_map_of_map_mul α kpSplitLog kpSplitLog_mul
  have h := Measure.integral_comp_smul_of_nonneg (α.map kpSplitLog)
    (fun x => f (kpSplitLog.symm x)) (n : ℝ) (hR := Nat.cast_nonneg _)
  rw [kpSplitLog.isClosedEmbedding.integral_map, kpSplitLog.isClosedEmbedding.integral_map,
    Module.finrank_self, pow_one] at h
  simpa only [← kpSplitLog_pow, Homeomorph.symm_apply_apply] using h

theorem kpSplitIntegral_eq_pow {n : ℕ} (hn : 0 < n) (f : ℝ≥0ˣ → F) :
    (∫ t, f t ∂α) = (n : ℝ) • ∫ t, f (t ^ n) ∂α := by
  rw [kpSplitIntegral_pow, smul_inv_smul₀ (by exact_mod_cast hn.ne' : (n : ℝ) ≠ 0)]

end Langlands.KazhdanPatterson
