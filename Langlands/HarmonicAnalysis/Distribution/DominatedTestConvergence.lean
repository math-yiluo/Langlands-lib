import Langlands.HarmonicAnalysis.Distribution.NormalizedOpenChartDistribution
import Langlands.HarmonicAnalysis.Distribution.QuadraticLevelCutoff
import Langlands.Analysis.LocalHaarIntegrability

/-! # Dominated convergence for distributions under smooth chart transfer -/

noncomputable section

open Filter Module MeasureTheory MeasureTheory.Measure Set TopologicalSpace
open scoped ContDiff Distributions Topology
open Langlands.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.HarmonicAnalysis

variable {E X : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [MeasurableSpace E] [BorelSpace E] [MeasurableSpace X] [BorelSpace X]
  {μ : Measure E} {ν : Measure X} {U : Opens E} {A : Opens X}

/-- Convergence to zero on tests dominated by a fixed test up to a constant
and eventually zero at almost every point. -/
def HasDominatedTestConvergence (μ : Measure E) (D : 𝓓'(U, ℂ)) : Prop :=
  ∀ (f : 𝓓(U, ℝ)) (F : ℕ → 𝓓(U, ℝ)) (C : ℝ),
    (∀ n x, ‖F n x‖ ≤ C * ‖f x‖) → (∀ᵐ x ∂μ, ∀ᶠ n in atTop, F n x = 0) →
      Tendsto (fun n => D (F n)) atTop (𝓝 0)

theorem hasDominatedTestConvergence_ofFun {v : E → ℂ} (hv : LocallyIntegrableOn v U μ) :
    HasDominatedTestConvergence μ (Distribution.ofFun U v μ ⊤) := by
  intro f F C hb ha
  simp only [Distribution.ofFun_apply hv]
  have hlim : Tendsto (fun n => ∫ x, F n x • v x ∂μ) atTop (𝓝 (∫ _ : E, (0 : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (F := fun n x => F n x • v x)
      (fun x => C * ‖f x • v x‖) (fun n => ((F n).integrable_smul hv).aestronglyMeasurable)
      ((f.integrable_smul hv).norm.const_mul _) (fun n => Eventually.of_forall fun x => ?_) ?_
    · rw [norm_smul, norm_smul, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (hb n x) (norm_nonneg _)
    · filter_upwards [ha] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [hx] with n hn
      rw [hn, zero_smul]
  simpa only [integral_zero] using hlim

omit [BorelSpace E] [BorelSpace X] in
theorem HasDominatedTestConvergence.comp {D : 𝓓'(A, ℂ)} (hD : HasDominatedTestConvergence ν D)
    (M : 𝓓(U, ℝ) →L[ℝ] 𝓓(A, ℝ)) (s : Set X) (p : X → E)
    (hnull : ∀ t : Set E, μ t = 0 → ν (s ∩ p ⁻¹' t) = 0)
    (hm : ∀ x ∈ s, ∃ c : ℝ, ∀ f : 𝓓(U, ℝ), M f x = c * f (p x))
    (hz : ∀ x ∉ s, ∀ f : 𝓓(U, ℝ), M f x = 0) :
    HasDominatedTestConvergence μ (D.comp M) := by
  intro f F C hb ha
  apply hD (M f) (fun n => M (F n)) C
  · intro n x
    by_cases h : x ∈ s
    · obtain ⟨c, hc⟩ := hm x h
      rw [hc, hc, norm_mul, norm_mul, mul_left_comm C]
      exact mul_le_mul_of_nonneg_left (hb n _) (norm_nonneg _)
    · rw [hz x h, hz x h, norm_zero, mul_zero]
  · apply ae_iff.mpr
    refine measure_mono_null ?_ (hnull _ (ae_iff.mp ha))
    intro x hx
    have h : x ∈ s := by
      by_contra hn
      exact hx (Eventually.of_forall fun n => hz x hn _)
    obtain ⟨c, hc⟩ := hm x h
    refine ⟨h, fun hp => hx ?_⟩
    filter_upwards [hp] with n hn
    rw [hc, hn, mul_zero]

omit [BorelSpace E] in
theorem HasDominatedTestConvergence.restrict {D : 𝓓'(U, ℂ)} (hD : HasDominatedTestConvergence μ D)
    {V : Opens E} (h : V ≤ U) :
    HasDominatedTestConvergence μ (restrictOpenDistribution h D) := by
  apply hD.comp _ univ id
  · intro t ht
    simpa using ht
  · exact fun x _ => ⟨1, fun f => by simp [h]⟩
  · exact fun x hx => (hx (mem_univ x)).elim

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ X]

theorem addHaar_image_null_chart (μ : Measure E) [μ.IsAddHaarMeasure] (ν : Measure X)
    [ν.IsAddHaarMeasure] {e : OpenPartialHomeomorph E X} (he : ContDiffOn ℝ ∞ e e.source)
    (L : E ≃L[ℝ] X) (t : Set E) (ht : μ t = 0) : ν (e.target ∩ e.symm ⁻¹' t) = 0 := by
  have h : μ ((L.symm ∘ e) '' (e.source ∩ t)) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero μ
      (((L.symm.contDiff.comp_contDiffOn he).differentiableOn (by simp)).mono inter_subset_left)
      (measure_mono_null inter_subset_right ht)
  have hL : MeasurableEmbedding L := L.toHomeomorph.toMeasurableEquiv.measurableEmbedding
  have : (μ.map L).IsAddHaarMeasure := L.isAddHaarMeasure_map μ
  have hsub : L ⁻¹' (e.target ∩ e.symm ⁻¹' t) ⊆ (L.symm ∘ e) '' (e.source ∩ t) := by
    intro y hy
    exact ⟨e.symm (L y), ⟨e.map_target hy.1, hy.2⟩,
      by simp only [Function.comp_apply, e.right_inv hy.1, L.symm_apply_apply]⟩
  rw [isAddLeftInvariant_eq_smul ν (μ.map L), Measure.smul_apply, hL.map_apply,
    measure_mono_null hsub h, smul_zero]

theorem HasDominatedTestConvergence.chart [μ.IsAddHaarMeasure] [ν.IsAddHaarMeasure]
    {D : 𝓓'(A, ℂ)} (hD : HasDominatedTestConvergence ν D)
    {e : OpenPartialHomeomorph E X} (he : ContDiffOn ℝ ∞ e e.source)
    (hi : ContDiffOn ℝ ∞ e.symm e.target) (L : E ≃L[ℝ] X)
    (hU : U ≤ chartSource e) (hA : e.target ⊆ A) :
    HasDominatedTestConvergence μ (jacobianNormalizedOpenChartDistribution he hi L hU hA D) := by
  apply hD.comp _ e.target e.symm (addHaar_image_null_chart μ ν he L)
  · intro x hx
    refine ⟨(chartAbsJacobian L e (e.symm x))⁻¹, fun f => ?_⟩
    rw [congrFun (coe_jacobianNormalizedOpenChartTestCLM he hi L hU hA f) x]
    let g := localScalarMultiplierCLM (contDiffOn_inv_chartAbsJacobian he hi L hU) f
    change chartTestToFullCLM e hi (TestFunction.monoCLM ℝ g) x = _
    rw [chartTestToFullCLM_apply_of_mem _ _ _ hx, mul_comm]
    have hg : ((TestFunction.monoCLM ℝ g : 𝓓(chartSource e, ℝ)) : E → ℝ) = g := by
      simp [hU]
    rw [hg]
    exact localScalarMultiplierCLM_apply _ _ _
  · intro x hx f
    rw [congrFun (coe_jacobianNormalizedOpenChartTestCLM he hi L hU hA f) x]
    exact chartTestToFullCLM_apply_of_notMem e hi _ hx

end Langlands.HarmonicAnalysis
