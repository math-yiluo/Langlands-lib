import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Equiv

/-! # Jacobians in coordinates with a contracting linear action -/

noncomputable section
set_option autoImplicit false

open Filter MeasureTheory MeasureTheory.Measure
open scoped Topology

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

variable {A E N : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
  [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem det_conjugate_deriv {f g : E → E} (e : E ≃L[ℝ] E)
    (h : ∀ x, g (e x) = e (f x)) {x : E} (hf : DifferentiableAt ℝ f x) :
    (fderiv ℝ g (e x)).det = (fderiv ℝ f x).det := by
  have he : (⇑e ∘ f ∘ ⇑e.symm) = g := by
    funext y
    rw [Function.comp_apply, Function.comp_apply, ← h, e.apply_symm_apply]
  have hf' : HasFDerivAt f (fderiv ℝ f x) (e.symm (e x)) := by
    rw [e.symm_apply_apply]
    exact hf.hasFDerivAt
  have hd := e.hasFDerivAt.comp (e x) (hf'.comp (e x) e.symm.hasFDerivAt)
  rw [he] at hd
  rw [hd.fderiv]
  exact LinearMap.det_conj (fderiv ℝ f x).toLinearMap e.toLinearEquiv

/-- Conjugation by a contracting action reduces a partial Jacobian to the origin. -/
theorem det_fderiv_of_contraction (f : A → E → E) (hf : ContDiff ℝ 1 (Function.uncurry f))
    (δ : ℝ → E ≃L[ℝ] E) (hδ : ∀ x, Tendsto (fun t => δ t x) atTop (𝓝 0))
    (a : A) (p : ℝ → A) (hp : Tendsto p atTop (𝓝 0))
    (he : ∀ t x, f (p t) (δ t x) = δ t (f a x)) (x : E) :
    (fderiv ℝ (f a) x).det = (fderiv ℝ (f 0) 0).det := by
  have hc : ContDiff ℝ 1 (Function.uncurry (fun z : A × E => f z.1)) :=
    hf.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have hd : Continuous (fun z : A × E => fderiv ℝ (f z.1) z.2) :=
    (hc.fderiv (n := 0) contDiff_snd (by simp)).continuous
  have ha : DifferentiableAt ℝ (f a) x :=
    ((hf.comp (contDiff_const (c := a) |>.prodMk contDiff_id)).differentiable (by simp)) x
  have ht := (ContinuousLinearMap.continuous_det.comp hd).continuousAt.tendsto.comp
    (hp.prodMk_nhds (hδ x))
  change Tendsto (fun t => (fderiv ℝ (f (p t)) (δ t x)).det) atTop
    (𝓝 (fderiv ℝ (f 0) 0).det) at ht
  simp_rw [fun t => det_conjugate_deriv (δ t) (he t) ha] at ht
  exact tendsto_nhds_unique tendsto_const_nhds ht

variable [FiniteDimensional ℝ E]

theorem measurePreserving_of_contraction [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [IsAddHaarMeasure μ] (f : A → E → E)
    (hf : ContDiff ℝ 1 (Function.uncurry f)) (h₀ : HasFDerivAt (f 0) (.id ℝ E) 0)
    (δ : ℝ → E ≃L[ℝ] E) (hδ : ∀ x, Tendsto (fun t => δ t x) atTop (𝓝 0))
    (a : A) (p : ℝ → A) (hp : Tendsto p atTop (𝓝 0))
    (he : ∀ t x, f (p t) (δ t x) = δ t (f a x)) (hb : Function.Bijective (f a)) :
    MeasurePreserving (f a) μ μ := by
  have ha : Differentiable ℝ (f a) :=
    (hf.comp (contDiff_const (c := a) |>.prodMk contDiff_id)).differentiable (by simp)
  have hd (x : E) : (fderiv ℝ (f a) x).det = 1 := by
    rw [det_fderiv_of_contraction f hf δ hδ a p hp he, h₀.fderiv]
    exact LinearMap.det_id
  refine ⟨ha.continuous.measurable, ?_⟩
  ext s hs
  rw [Measure.map_apply ha.continuous.measurable hs]
  have hm := lintegral_abs_det_fderiv_eq_addHaar_image μ
    (hs.preimage ha.continuous.measurable) (fun x _ => (ha x).hasFDerivAt.hasFDerivWithinAt)
    hb.1.injOn
  simpa [hd, Set.image_preimage_eq s hb.2] using hm

variable [Group N] [TopologicalSpace N] [IsTopologicalGroup N]

/-- Global group coordinates in which a family of contracting automorphisms is linear. -/
structure ContractingChart (E N : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Group N] [TopologicalSpace N] where
  chart : E ≃ₜ N
  zero : chart 0 = 1
  smooth : ContDiff ℝ 1 (fun z : E × E => chart.symm (chart z.1 * chart z.2))
  δ : ℝ → E ≃L[ℝ] E
  tendsto : ∀ x, Tendsto (fun t => δ t x) atTop (𝓝 0)
  equivariant : ∀ t x y, chart.symm (chart (δ t x) * chart (δ t y)) =
    δ t (chart.symm (chart x * chart y))

namespace ContractingChart

variable (C : ContractingChart E N) [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [IsAddHaarMeasure μ]

theorem left (x : E) :
    MeasurePreserving (fun y => C.chart.symm (C.chart x * C.chart y)) μ μ := by
  let f (a y : E) := C.chart.symm (C.chart a * C.chart y)
  have h₀ : f 0 = id := by
    funext y
    simp [f, C.zero]
  refine measurePreserving_of_contraction μ f C.smooth ?_ C.δ C.tendsto x
    (fun t => C.δ t x) (C.tendsto x) (fun t => C.equivariant t x) ?_
  · rw [h₀]
    exact hasFDerivAt_id 0
  · exact (C.chart.trans ((Homeomorph.mulLeft (C.chart x)).trans C.chart.symm)).bijective

theorem haar [MeasurableSpace N] [BorelSpace N] : IsHaarMeasure (μ.map C.chart) := by
  have := IsFiniteMeasureOnCompacts.map μ C.chart
  have := C.chart.continuous.isOpenPosMeasure_map C.chart.surjective (μ := μ)
  refine { map_mul_left_eq_self := ?_ }
  intro n
  obtain ⟨x, rfl⟩ := C.chart.surjective n
  have hm : Measurable (fun z => C.chart x * z) := (continuous_const.mul continuous_id).measurable
  have he : (fun z => C.chart x * z) ∘ C.chart =
      C.chart ∘ (fun y => C.chart.symm (C.chart x * C.chart y)) := by
    funext y
    simp
  rw [Measure.map_map hm C.chart.measurable, he,
    ← Measure.map_map C.chart.measurable (C.left μ x).measurable, (C.left μ x).map_eq]

end ContractingChart
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
