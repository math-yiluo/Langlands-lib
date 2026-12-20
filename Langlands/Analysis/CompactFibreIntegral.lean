import Langlands.Analysis.ContinuousOperatorKernel

/-! # Integrated fibre action on a compact coordinate set -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1500000
open MeasureTheory Filter Set
open scoped ENNReal

namespace Langlands.Analysis

variable {V Y F : Type*} [TopologicalSpace V] [MeasurableSpace V] [BorelSpace V] [T2Space V]
  [MeasurableSpace Y] [NormedAddCommGroup F] [NormedSpace ℂ F]
  {L : Set V} [CompactSpace L] (η : Measure Y) (i : Y → V) (hi : Measurable i)
  (hL : η (i ⁻¹' L) ≠ ∞) (σ : Y → F →L[ℂ] F) (hn : ∀ y w, ‖σ y w‖ = ‖w‖)
  (hm : ∀ w, AEStronglyMeasurable (fun y => σ y w) η)

private def pull (f : C(L,ℂ)) (y : Y) : ℂ :=
  Function.extend (Subtype.val : L → V) f (fun _ => 0) (i y)

omit [MeasurableSpace Y] [MeasurableSpace V] [BorelSpace V] [T2Space V] [CompactSpace L] in
private theorem pull_mem (f : C(L,ℂ)) {y : Y} (h : i y ∈ L) : pull i f y = f ⟨i y,h⟩ :=
  Subtype.val_injective.extend_apply _ _ (⟨i y,h⟩ : L)

omit [MeasurableSpace Y] [MeasurableSpace V] [BorelSpace V] [T2Space V] [CompactSpace L] in
private theorem pull_out (f : C(L,ℂ)) {y : Y} (h : i y ∉ L) : pull i f y = 0 :=
  Function.extend_apply' _ _ _ (by rintro ⟨z,hz⟩; exact h (hz ▸ z.property))

include hi hL hn hm in
private theorem fibre_bound (f : C(L,ℂ)) (w : F) :
    Integrable (fun y => pull i f y • σ y w) η ∧
    ‖∫ y, pull i f y • σ y w ∂η‖ ≤ η.real (i ⁻¹' L) * ‖f‖ * ‖w‖ := by
  have h : MeasurableSet L := isCompact_iff_compactSpace.mpr ‹CompactSpace L› |>.measurableSet
  have hp : Measurable (pull i f) :=
    ((MeasurableEmbedding.subtype_coe h).measurable_extend f.continuous.measurable
      (measurable_const (a := (0 : ℂ)))).comp hi
  have hx : Integrable ((i ⁻¹' L).indicator (fun _ => ‖f‖ * ‖w‖)) η :=
    (integrable_indicator_iff (hi h)).mpr (integrableOn_const hL)
  have hb : ∀ᵐ y ∂η, ‖pull i f y • σ y w‖ ≤ (i ⁻¹' L).indicator (fun _ => ‖f‖ * ‖w‖) y := by
    filter_upwards with y
    rw [norm_smul,hn]
    by_cases hy : i y ∈ L
    · rw [pull_mem i f hy,indicator_of_mem (show y ∈ i ⁻¹' L from hy)]
      exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)
    · rw [pull_out i f hy,indicator_of_notMem (show y ∉ i ⁻¹' L from hy),norm_zero,zero_mul]
  refine ⟨hx.mono' (hp.aestronglyMeasurable.smul (hm w)) hb,
    (norm_integral_le_of_norm_le hx hb).trans ?_⟩
  rw [integral_indicator (hi h),setIntegral_const,smul_eq_mul,mul_assoc]

include hi hL hn hm in
private def fibreOp (f : C(L,ℂ)) : F →L[ℂ] F :=
  let A : F →ₗ[ℂ] F := {
    toFun := fun w => ∫ y, pull i f y • σ y w ∂η
    map_add' := by
      intro w z
      simp only [map_add,smul_add]
      exact integral_add (fibre_bound η i hi hL σ hn hm f w).1
        (fibre_bound η i hi hL σ hn hm f z).1
    map_smul' := by
      intro c w
      simp only [map_smul,smul_comm (pull i f _) c]
      exact integral_smul c (fun y => pull i f y • σ y w) }
  A.mkContinuous (η.real (i ⁻¹' L) * ‖f‖) (fun w => (fibre_bound η i hi hL σ hn hm f w).2)

/-- Integrate the pullback of a continuous test, extended by zero outside its
compact coordinate set, against a strongly measurable isometric family. -/
def compactFibreIntegral [CompleteSpace F] : C(L,ℂ) →L[ℂ] F →L[ℂ] F := by
  let A : C(L,ℂ) →ₗ[ℂ] F →L[ℂ] F := {
    toFun := fibreOp η i hi hL σ hn hm
    map_add' := by
      intro f g
      ext w
      have he (y : Y) : pull i (f + g) y = pull i f y + pull i g y := by
        by_cases h : i y ∈ L
        · simp only [pull_mem i _ h,ContinuousMap.add_apply]
        · simp only [pull_out i _ h,add_zero]
      change (∫ y, pull i (f + g) y • σ y w ∂η) = _
      simp only [he,add_smul]
      exact integral_add (fibre_bound η i hi hL σ hn hm f w).1
        (fibre_bound η i hi hL σ hn hm g w).1
    map_smul' := by
      intro c f
      ext w
      have he (y : Y) : pull i (c • f) y = c * pull i f y := by
        by_cases h : i y ∈ L
        · simp only [pull_mem i _ h,ContinuousMap.smul_apply,smul_eq_mul]
        · simp only [pull_out i _ h,mul_zero]
      change (∫ y, pull i (c • f) y • σ y w ∂η) = _
      simp only [he,mul_smul]
      exact integral_smul c (fun y => pull i f y • σ y w) }
  exact A.mkContinuous (η.real (i ⁻¹' L)) fun f => (A f).opNorm_le_bound
    (by positivity) fun w => (fibre_bound η i hi hL σ hn hm f w).2

variable [CompleteSpace F]

/-- The measure of the coordinate preimage bounds the operator norm. -/
theorem compactFibreIntegral_norm_le :
    ‖compactFibreIntegral η i hi hL σ hn hm‖ ≤ η.real (i ⁻¹' L) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) (fun f => ?_)
  exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
    (fun w => (fibre_bound η i hi hL σ hn hm f w).2)

/-- Tests already supported in the coordinate set give the usual integral. -/
theorem compactFibreIntegral_apply (f : V → ℂ) (hc : Continuous f)
    (hs : ∀ v, v ∉ L → f v = 0) (w : F) :
    compactFibreIntegral η i hi hL σ hn hm ⟨fun v => f v,hc.comp continuous_subtype_val⟩ w =
      ∫ y, f (i y) • σ y w ∂η := by
  let g : C(L,ℂ) := ⟨fun v => f v,hc.comp continuous_subtype_val⟩
  change (∫ y, pull i g y • σ y w ∂η) = _
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only
  by_cases hy : i y ∈ L
  · rw [pull_mem i g hy]
    rfl
  · rw [pull_out i g hy,hs _ hy]

end Langlands.Analysis
