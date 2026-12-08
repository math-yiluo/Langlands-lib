import Langlands.Representation.Archimedean.RightCoordinateDensity
import Mathlib.MeasureTheory.Function.Jacobian

/-! # Measures from right-invariant coordinate densities -/

noncomputable section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ContDiff ENNReal Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G]
  [MeasurableSpace F] [MeasurableSpace G]

/-- Push the right coordinate density, integrated against a fixed additive
Haar measure on the parameter space, to the target of an open chart. -/
def rightCoordinateMeasure (L : F ≃L[ℝ] E) (σ : Measure F)
    (e : OpenPartialHomeomorph F G) (f : F → G) : Measure G :=
  ((σ.restrict e.source).withDensity (fun p ↦ ENNReal.ofReal (rightCoordinateDensity I L f p))).map f

variable (L : F ≃L[ℝ] E) (σ : Measure F)
  [BorelSpace F] [BorelSpace G] [LieGroup I ∞ G]

omit [FiniteDimensional ℝ F] [LieGroup I ∞ G] in
theorem rightCoordinateMeasure_apply (e : OpenPartialHomeomorph F G)
    {f : F → G} (hf : Continuous f) {A : Set G} (hA : MeasurableSet A) :
    rightCoordinateMeasure I L σ e f A =
      ∫⁻ p in e.source ∩ f ⁻¹' A, ENNReal.ofReal (rightCoordinateDensity I L f p) ∂σ := by
  have hpre := hf.measurable hA
  rw [rightCoordinateMeasure, Measure.map_apply hf.measurable hA,
    withDensity_apply _ hpre, Measure.restrict_restrict hpre, inter_comm]

/-- Chart parametrizations with globally smooth representatives give the same
measure on the overlap when the second chart has smooth inverse and the right
coordinate densities use a common normalization and additive Haar measure. -/
theorem rightCoordinateMeasure_restrict_inter [σ.IsAddHaarMeasure]
    (e e' : OpenPartialHomeomorph F G) {f f' : F → G}
    (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (hf' : ContMDiff 𝓘(ℝ, F) I ∞ f')
    (hfe : EqOn f e e.source) (hfe' : EqOn f' e' e'.source)
    (hs' : ContMDiffOn I 𝓘(ℝ, F) ∞ e'.symm e'.target) :
    (rightCoordinateMeasure I L σ e f).restrict (e.target ∩ e'.target) =
      (rightCoordinateMeasure I L σ e' f').restrict (e.target ∩ e'.target) := by
  ext A hA
  let B := A ∩ (e.target ∩ e'.target)
  have hB : MeasurableSet B :=
    hA.inter (e.open_target.measurableSet.inter e'.open_target.measurableSet)
  rw [Measure.restrict_apply hA, Measure.restrict_apply hA,
    rightCoordinateMeasure_apply I L σ e hf.continuous hB,
    rightCoordinateMeasure_apply I L σ e' hf'.continuous hB]
  let S := e.source ∩ f ⁻¹' B
  let S' := e'.source ∩ f' ⁻¹' B
  let q := e'.symm ∘ f
  have hS : MeasurableSet S := e.open_source.measurableSet.inter (hf.continuous.measurable hB)
  have hq (p : F) (hp : p ∈ S) : DifferentiableAt ℝ q p := by
    have hp' : f p ∈ e'.target := hp.2.2.2
    have h := (hs'.contMDiffAt (e'.open_target.mem_nhds hp')).comp p hf.contMDiffAt
    exact h.contDiffAt.differentiableAt (by simp)
  have hqeq (p : F) (hp : p ∈ S) : f' (q p) = f p := by
    have hpt : f p ∈ e'.target := hp.2.2.2
    exact (hfe' (e'.map_target hpt)).trans (e'.right_inv hpt)
  have hqinj : InjOn q S := by
    intro p hp z hz h
    have hh : f p = f z := by rw [← hqeq p hp, ← hqeq z hz, h]
    exact e.injOn hp.1 hz.1 ((hfe hp.1).symm.trans (hh.trans (hfe hz.1)))
  have hqS : q '' S = S' := by
    ext t
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨e'.map_target hp.2.2.2, by change f' (q p) ∈ B; rw [hqeq p hp]; exact hp.2⟩
    · intro ht
      let p := e.symm (f' t)
      have hpt : f' t ∈ e.target := ht.2.2.1
      have hp : p ∈ e.source := e.map_target hpt
      have h : f p = f' t := (hfe hp).trans (e.right_inv hpt)
      refine ⟨p, ⟨hp, ?_⟩, ?_⟩
      · change f p ∈ B
        rw [h]
        exact ht.2
      · change e'.symm (f p) = t
        rw [h, hfe' ht.1, e'.left_inv ht.1]
  change (∫⁻ p in S, ENNReal.ofReal (rightCoordinateDensity I L f p) ∂σ) =
    ∫⁻ t in S', ENNReal.ofReal (rightCoordinateDensity I L f' t) ∂σ
  rw [← hqS, lintegral_image_eq_lintegral_abs_det_fderiv_mul σ hS
    (fun p hp ↦ (hq p hp).hasFDerivAt.hasFDerivWithinAt) hqinj]
  apply setLIntegral_congr_fun hS
  intro p hp
  have heq : f =ᶠ[𝓝 p] f' ∘ q := by
    filter_upwards [hf.continuous.continuousAt.preimage_mem_nhds
      (e'.open_target.mem_nhds (show f p ∈ e'.target from hp.2.2.2))] with z hz
    change f z = f' (q z)
    exact (e'.right_inv hz).symm.trans (hfe' (e'.map_target hz)).symm
  change ENNReal.ofReal (rightCoordinateDensity I L f p) =
    ENNReal.ofReal |(fderiv ℝ q p).det| * ENNReal.ofReal (rightCoordinateDensity I L f' (q p))
  rw [rightCoordinateDensity_eventuallyEq I L heq,
    rightCoordinateDensity_comp I L (hf'.contMDiffAt.mdifferentiableAt (by simp)) (hq p hp),
    mul_comm (rightCoordinateDensity I L f' (q p)), ENNReal.ofReal_mul (abs_nonneg _)]

end Langlands.Archimedean
