import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.RepresentationTheory.Basic
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Integral.Prod

/-! # Bochner integrals of vector-valued spectral families -/

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace Langlands.Analysis

/-- If the fibres of a jointly measurable vector-valued function represent a Bochner-integrable
family in `L²`, the pointwise integral represents its Bochner integral. -/
theorem coeFn_integral_l2_vector_ae_eq {E X Y : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [MeasurableSpace X] [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SFinite ν]
    {A : Y → Lp E 2 μ} {f : Y × X → E} (hA : Integrable A ν)
    (hf : AEStronglyMeasurable f (ν.prod μ))
    (hrep : ∀ᵐ y ∂ν, (A y : X → E) =ᵐ[μ] fun x => f (y, x)) :
    ((∫ y, A y ∂ν : Lp E 2 μ) : X → E) =ᵐ[μ] fun x => ∫ y, f (y, x) ∂ν := by
  classical
  have htest (s : Set X) (hs : MeasurableSet s) (hμs : μ s < ∞) :
      IntegrableOn (fun x => (∫ y, A y ∂ν : Lp E 2 μ) x) s μ ∧
      IntegrableOn (fun x => ∫ y, f (y, x) ∂ν) s μ ∧
      (∫ x in s, (∫ y, A y ∂ν : Lp E 2 μ) x ∂μ) =
        ∫ x in s, (∫ y, f (y, x) ∂ν) ∂μ := by
    let χ : Lp ℝ 2 μ := indicatorConstLp 2 hs hμs.ne 1
    let B := (ContinuousLinearMap.lsmul ℝ ℝ (E := E)).flip
    let L : Lp E 2 μ →L[ℝ] Lp E 1 μ := (B.holderL μ 2 2 1).flip χ
    have hL (a : Lp E 2 μ) : (L a : X → E) =ᵐ[μ] s.indicator a := by
      have hχ : (χ : X → ℝ) =ᵐ[μ] s.indicator (fun _ => (1 : ℝ)) := indicatorConstLp_coeFn
      filter_upwards [B.coeFn_holder (r := 1) a χ, hχ] with x hx hχx
      change B.holder 1 a χ x = _
      rw [hx]
      change χ x • a x = _
      rw [hχx]
      by_cases hxs : x ∈ s <;> simp [hxs]
    have hLi (a : Lp E 2 μ) : IntegrableOn (a : X → E) s μ :=
      (integrable_indicator_iff hs).1 ((L1.integrable_coeFn (L a)).congr (hL a))
    have hLn (a : Lp E 2 μ) : ‖L a‖ = ∫ x in s, ‖a x‖ ∂μ := by
      rw [L1.norm_eq_integral_norm, ← integral_indicator hs]
      apply integral_congr_ae
      filter_upwards [hL a] with x hx
      rw [hx]
      exact norm_indicator_eq_indicator_norm _ _
    let J : Lp E 2 μ →L[ℝ] E := (L1.integralCLM' ℝ).comp L
    have hJ (a : Lp E 2 μ) : J a = ∫ x in s, a x ∂μ := by
      change L1.integralCLM' ℝ (L a) = _
      rw [← L1.integral_eq', L1.integral_eq_integral, ← integral_indicator hs]
      exact integral_congr_ae (hL a)
    let : IsFiniteMeasure (μ.restrict s) := ⟨by simpa using hμs⟩
    have hf' : AEStronglyMeasurable f (ν.prod (μ.restrict s)) :=
      hf.mono_measure (Measure.prod_mono le_rfl Measure.restrict_le_self)
    have hfr : Integrable f (ν.prod (μ.restrict s)) := by
      apply (integrable_prod_iff hf').2
      refine ⟨?_, ?_⟩
      · filter_upwards [hrep] with y hy
        exact (hLi (A y)).congr (ae_restrict_of_ae hy)
      · refine (L.integrable_comp hA).norm.congr ?_
        filter_upwards [hrep] with y hy
        exact (hLn (A y)).trans (integral_congr_ae (ae_restrict_of_ae (hy.fun_comp norm)))
    refine ⟨hLi _, hfr.integral_prod_right, ?_⟩
    calc
      _ = J (∫ y, A y ∂ν) := (hJ _).symm
      _ = ∫ y, J (A y) ∂ν := (J.integral_comp_comm hA).symm
      _ = ∫ y, (∫ x in s, f (y, x) ∂μ) ∂ν := by
        apply integral_congr_ae
        filter_upwards [hrep] with y hy
        exact (hJ (A y)).trans (integral_congr_ae (ae_restrict_of_ae hy))
      _ = _ := integral_integral_swap hfr
  exact ae_eq_of_forall_setIntegral_eq_of_sigmaFinite
    (fun s hs hμs => (htest s hs hμs).1)
    (fun s hs hμs => (htest s hs hμs).2.1)
    (fun s hs hμs => (htest s hs hμs).2.2)

/-- Projecting an integrated action to one spectral component and evaluating
its representative almost everywhere. -/
theorem coeFn_integral_smul_projection {E B X Y : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup B] [NormedSpace ℂ B] [CompleteSpace B]
    [MeasurableSpace X] [MeasurableSpace Y] [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace.PseudoMetrizableSpace X] [TopologicalSpace.PseudoMetrizableSpace Y]
    [SecondCountableTopology X] [SecondCountableTopology Y]
    [OpensMeasurableSpace X] [OpensMeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} [SigmaFinite μ] [SFinite ν]
    (P : B →L[ℂ] Lp E 2 μ) (f : Y → ℂ) (T : Y → B) (v : Lp E 2 μ)
    (U : Y → X → E →ₗᵢ[ℂ] E) (hc : ∀ z, Continuous fun p : Y × X => U p.1 p.2 z)
    (hf : Continuous f) (hi : Integrable (fun y => f y • T y) ν)
    (hr : ∀ y, ⇑(P (T y)) =ᵐ[μ] fun x => U y x (v x)) :
    ⇑(P (∫ y, f y • T y ∂ν)) =ᵐ[μ] fun x => ∫ y, f y • U y x (v x) ∂ν := by
  let : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ ℂ E
  have h : Continuous (fun p : (Y × X) × E => U p.1.1 p.1.2 p.2) :=
    continuous_prod_of_continuous_lipschitzWith' _ 1
      (fun p => (U p.1 p.2).isometry.lipschitzWith) hc
  rw [← P.integral_comp_comm hi]
  refine coeFn_integral_l2_vector_ae_eq (f := fun p => f p.1 • U p.1 p.2 (v p.2))
    (P.integrable_comp hi) ?_ ?_
  · exact (hf.comp continuous_fst).aestronglyMeasurable.smul
      (h.comp_aestronglyMeasurable (continuous_id.aestronglyMeasurable.prodMk
        ((Lp.aestronglyMeasurable v).comp_snd)))
  · refine Filter.Eventually.of_forall fun y => ?_
    rw [map_smul]
    filter_upwards [Lp.coeFn_smul (f y) (P (T y)), hr y] with x hx hy
    exact hx.trans (congrArg (f y • ·) hy)

/-- Integrability and transport of strong averages for an isometric orbit. -/
theorem integral_smul_isometric_orbit {V W Y : Type*}
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    [NormedAddCommGroup W] [NormedSpace ℂ W] [CompleteSpace W]
    [MeasurableSpace Y] [TopologicalSpace Y] [SecondCountableTopology Y]
    [OpensMeasurableSpace Y] {ν : Measure Y} (L : V →ₗᵢ[ℂ] W) {u : Y → V} {w : Y → W}
    {v : V} (hu : Continuous u) (hn : ∀ y, ‖u y‖ = ‖v‖) (hw : ∀ y, L (u y) = w y)
    {f : Y → ℂ} (hf : Integrable f ν) :
    Integrable (fun y => f y • u y) ν ∧ Integrable (fun y => f y • w y) ν ∧
    L (∫ y, f y • u y ∂ν) = ∫ y, f y • w y ∂ν := by
  have hi : Integrable (fun y => f y • u y) ν := by
    refine (hf.norm.mul_const ‖v‖).mono'
      (hf.aestronglyMeasurable.smul hu.aestronglyMeasurable) ?_
    exact Filter.Eventually.of_forall fun y => by simp [norm_smul, hn]
  have h : (fun y => f y • w y) = fun y => L.toContinuousLinearMap (f y • u y) :=
    funext fun y => by simp [hw]
  rw [h]
  exact ⟨hi, L.toContinuousLinearMap.integrable_comp hi,
    (L.toContinuousLinearMap.integral_comp_comm hi).symm⟩

end Langlands.Analysis
