import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Interval

/-! # The primitive operator on continuous maps on a compact interval -/

open Set
open scoped Interval Topology

noncomputable section

set_option autoImplicit false

namespace Langlands.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  {a b : ℝ} [Fact (a ≤ b)]

private theorem hasDerivAt_primitive_IccExtendCM (f : C(Icc a b, E)) (c t : ℝ) :
    HasDerivAt (fun u => ∫ s in c..u, ContinuousMap.IccExtendCM f s)
      (ContinuousMap.IccExtendCM f t) t := by
  have hc := (ContinuousMap.IccExtendCM f).continuous
  exact intervalIntegral.integral_hasDerivAt_right (hc.intervalIntegrable _ _)
    hc.stronglyMeasurable.stronglyMeasurableAtFilter hc.continuousAt

/-- Take the primitive based at `c`, with operator norm bounded by the interval length. -/
def compactIntervalPrimitiveCLM (c : Icc a b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  LinearMap.mkContinuous
    { toFun := fun f =>
        ⟨fun t => ∫ s in (c : ℝ)..(t : ℝ), ContinuousMap.IccExtendCM f s,
          (continuous_iff_continuousAt.mpr fun t =>
            (hasDerivAt_primitive_IccExtendCM f c t).continuousAt).comp continuous_subtype_val⟩
      map_add' := fun f g => ContinuousMap.ext fun t =>
        intervalIntegral.integral_add
          ((ContinuousMap.IccExtendCM f).continuous.intervalIntegrable _ _)
          ((ContinuousMap.IccExtendCM g).continuous.intervalIntegrable _ _)
      map_smul' := fun r f => ContinuousMap.ext fun t => intervalIntegral.integral_smul r _ }
    (b - a) (fun f => by
      refine (ContinuousMap.norm_le _ (mul_nonneg (sub_nonneg.mpr (Fact.out : a ≤ b))
        (norm_nonneg f))).mpr fun t => ?_
      change ‖∫ s in (c : ℝ)..(t : ℝ), ContinuousMap.IccExtendCM f s‖ ≤ _
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (fun s _ => ContinuousMap.norm_coe_le_norm f (ContinuousMap.projIccCM s))).trans ?_
      rw [mul_comm (b - a)]
      exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [c.2.2, t.2.1],
        by linarith [c.2.1, t.2.2]⟩) (norm_nonneg f))

theorem compactIntervalPrimitiveCLM_apply (c t : Icc a b) (f : C(Icc a b, E)) :
    compactIntervalPrimitiveCLM c f t =
      ∫ s in (c : ℝ)..(t : ℝ), ContinuousMap.IccExtendCM f s := rfl

@[simp]
theorem compactIntervalPrimitiveCLM_apply_base (c : Icc a b) (f : C(Icc a b, E)) :
    compactIntervalPrimitiveCLM c f c = 0 := by
  rw [compactIntervalPrimitiveCLM_apply, intervalIntegral.integral_same]

@[simp]
theorem compactIntervalPrimitiveCLM_apply_const (c t : Icc a b) (e : E) :
    compactIntervalPrimitiveCLM c (ContinuousMap.const (Icc a b) e) t =
      ((t : ℝ) - (c : ℝ)) • e := by
  exact intervalIntegral.integral_const e

theorem hasDerivAt_IccExtendCM_compactIntervalPrimitiveCLM (c : Icc a b)
    (f : C(Icc a b, E)) {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (ContinuousMap.IccExtendCM (compactIntervalPrimitiveCLM c f))
      (f ⟨t, Ioo_subset_Icc_self ht⟩) t := by
  have h := hasDerivAt_primitive_IccExtendCM f c t
  rw [ContinuousMap.IccExtendCM_of_mem (Ioo_subset_Icc_self ht)] at h
  refine h.congr_of_eventuallyEq ?_
  filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
  rw [ContinuousMap.IccExtendCM_of_mem hs, compactIntervalPrimitiveCLM_apply]

end Langlands.Analysis
