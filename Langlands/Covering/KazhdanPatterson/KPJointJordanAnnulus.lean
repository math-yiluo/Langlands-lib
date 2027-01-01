import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanArchHaar
import Langlands.Global.InfiniteAdelicTangentComplexification
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # The logarithmic integral for a Jordan dilation -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 250000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open scoped NNReal
open Langlands.Global Set Metric
open scoped Classical

section Polar
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Nontrivial E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (σ : Measure E) [σ.IsAddHaarMeasure]
local notation "d" => Module.finrank ℝ E

/-- Integrating the inverse volume factor on a concentric open annulus. -/
theorem integral_inv_dim_ball {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) :
    (∫ z in ball (0 : E) 1, if a < ‖z‖ then (‖z‖ ^ d)⁻¹ else 0 ∂σ) =
      σ.real (ball 0 1) * (-Real.log (a ^ d)) := by
  let f : ℝ → ℝ := fun r => if r ∈ Ioo a 1 then (r ^ d)⁻¹ else 0
  have he : (ball (0 : E) 1).indicator (fun z => if a < ‖z‖ then (‖z‖ ^ d)⁻¹ else 0) =
      fun z => f ‖z‖ := by
    funext z
    by_cases h : ‖z‖ < 1 <;> simp [indicator, f, h]
  have hdim : 0 < d := Module.finrank_pos
  have hi : (∫ r in Ioi (0 : ℝ), r ^ (d - 1) • f r) = Real.log (1 / a) := by
    rw [← integral_inv_of_pos ha one_pos, intervalIntegral.integral_of_le ha',integral_Ioc_eq_integral_Ioo,
      ← integral_indicator measurableSet_Ioo, ← setIntegral_eq_integral_of_forall_compl_eq_zero
        (s := Ioi (0 : ℝ)) (f := (Ioo a 1).indicator (fun t : ℝ => t⁻¹))]
    · refine setIntegral_congr_fun measurableSet_Ioi ?_
      intro r hr
      have hr' : 0 < r := hr
      change r ^ (d - 1) • f r = (Ioo a 1).indicator (fun y : ℝ => y⁻¹) r
      by_cases h : r ∈ Ioo a 1
      · rw [indicator_of_mem h, show f r = (r ^ d)⁻¹ from ite_eq_left h, smul_eq_mul]
        rw [show r ^ d = r ^ (d - 1) * r by rw [← pow_succ, Nat.sub_add_cancel hdim]]
        field_simp
      · rw [indicator_of_notMem h, show f r = 0 from ite_eq_right h, smul_zero]
    · intro r hr
      exact indicator_of_notMem (fun h : r ∈ Ioo a 1 => hr (ha.trans h.1)) _
  rw [← integral_indicator measurableSet_ball,he,integral_fun_norm_addHaar σ f,hi,
    Real.log_pow,one_div,Real.log_inv,nsmul_eq_mul,smul_eq_mul]
  ring
end Polar

variable (F : Type) [Field F] [NumberField F] (w : InfinitePlace F)
local notation "L" => InfiniteCompletion F w
local notation "B" => ball (0 : L) 1
private local instance : MeasurableSpace (InfiniteCompletion F w) := borel _
private local instance : BorelSpace (InfiniteCompletion F w) := ⟨rfl⟩
variable (σ : Measure (InfiniteCompletion F w)) [σ.IsAddHaarMeasure]

/-- Logarithm of the normalized absolute value at the selected place. -/
def jordanLocalLog (y : L) : ℝ := Real.log (‖y‖ ^ w.mult)

theorem jordanLocalLog_unit (y : Lˣ) : jordanLocalLog F w y.val =
    Real.log ((IdeleAbsoluteValue.full F (infiniteIdeleInclusion F w y) : ℝ≥0) : ℝ) := by
  rw [jordanLocalLog, jordanArchNorm, NNReal.coe_pow, coe_nnnorm]

omit [NumberField F] in
/-- After restricting the original coordinate to a ball of radius `R`, the
transformed integral has an additive constant independent of `y`. -/
theorem integral_jordan_annulus {R : ℝ} (hR : 0 < R) {y : L} (hy : y ≠ 0) (hr : ‖y‖ ≤ R) (c : ℂ) :
    (∫ z in B, (‖z‖ ^ w.mult)⁻¹ • (if ‖y‖ < ‖z‖ * R then c else 0) ∂σ) =
      σ.real (B) • ((Real.log (R ^ w.mult) - jordanLocalLog F w y) • c) := by
  let := InfinitePlaceGroupPoints.completionRCLike F w
  have h := integral_inv_dim_ball σ (div_pos (norm_pos_iff.mpr hy) hR) (div_le_one_of_le₀ hr hR.le)
  rw [InfiniteAdelicGroupPoints.finrank_completion F w] at h
  have he (z : L) : (‖z‖ ^ w.mult)⁻¹ • (if ‖y‖ < ‖z‖ * R then c else 0) =
      (if ‖y‖ / R < ‖z‖ then (‖z‖ ^ w.mult)⁻¹ else 0) • c := by
    simp only [div_lt_iff₀ hR]
    split <;> simp
  simp_rw [he]
  rw [integral_smul_const,h,div_pow,Real.log_div (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))
    (pow_ne_zero _ hR.ne'),neg_sub, mul_smul,jordanLocalLog]

end Langlands.KazhdanPatterson.RankTwoMoments
