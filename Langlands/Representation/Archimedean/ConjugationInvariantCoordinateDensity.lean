import Langlands.Analysis.LocalDensityPreservingFlow
import Langlands.HarmonicAnalysis.Distribution.LocalDensityNormalization
import Langlands.Representation.Archimedean.RightCoordinateDensity

/-! # Infinitesimal conjugation preservation of the Lie group density -/

noncomputable section

open Function Set Filter TopologicalSpace
open scoped ContDiff Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

variable (e : OpenPartialHomeomorph F G)
  (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
  {f : F → G} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (hfe : EqOn f e e.source)

omit [Group G] [LieGroup I ∞ G] in
include he hs hfe in
/-- A map agreeing with a smooth partial diffeomorphism is a local diffeomorphism
throughout the source of the partial diffeomorphism. -/
theorem isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph :
    IsLocalDiffeomorphOn 𝓘(ℝ, F) I ∞ f e.source := by
  intro p
  exact ⟨{
    toPartialEquiv := e.toPartialEquiv
    open_source := e.open_source
    open_target := e.open_target
    contMDiffOn_toFun := he
    contMDiffOn_invFun := hs }, p.property, hfe⟩

include hf in
private theorem exists_coordinate_identityCurve {p : F}
    (hfp : IsLocalDiffeomorphAt 𝓘(ℝ, F) I ∞ f p) (X : E) :
    ∃ a : ℝ → G, ContMDiff 𝓘(ℝ, ℝ) I ∞ a ∧ a 0 = 1 ∧
      HasMFDerivAt 𝓘(ℝ, ℝ) I a 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight X) := by
  obtain ⟨A, hA⟩ := isInvertible_rightCoordinateDerivative I hfp
  let v : F := A.symm X
  have hv : rightCoordinateDerivative I f p v = X := by
    rw [← hA]
    exact A.apply_symm_apply X
  let c (t : ℝ) := p + t • v
  let B (q : F) := f q * (f p)⁻¹
  let a := B ∘ c
  have hc : ContDiff ℝ ∞ c := contDiff_const.add (contDiff_id.smul contDiff_const)
  have hB : ContMDiff 𝓘(ℝ, F) I ∞ B := hf.mul contMDiff_const
  have h₀ : a 0 = 1 := by simp [a, B, c]
  refine ⟨a, hB.comp hc.contMDiff, h₀, ?_⟩
  have hB' : HasMFDerivAt 𝓘(ℝ, F) I B (c 0)
      (rightCoordinateDerivative (E := E) (F := F) I f p) := by
    rw [show c 0 = p by simp [c]]
    exact (hB.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
  have hc' : HasFDerivAt c ((ContinuousLinearMap.id ℝ ℝ).smulRight v) 0 :=
    ((ContinuousLinearMap.id ℝ ℝ).smulRight v).hasFDerivAt.const_add p
  refine (hB'.comp 0 hc'.hasMFDerivAt).congr_mfderiv ?_
  apply ContinuousLinearMap.ext
  intro t
  change rightCoordinateDerivative I f p ((show ℝ from t) • v) = (show ℝ from t) • X
  rw [map_smul, hv]

include hs hf hfe in
/-- Conjugation of the values of the coordinate map transforms the density by the
absolute adjoint determinant and the Jacobian of the coordinate change. -/
theorem rightCoordinateDensity_conjugation_in_coordinates (L : F ≃L[ℝ] E)
    {p : F} (a : G) (hp : a * f p * a⁻¹ ∈ e.target) :
    rightCoordinateDensity I L f (e.symm (a * f p * a⁻¹)) *
        |(fderiv ℝ (fun q ↦ e.symm (a * f q * a⁻¹)) p).det| =
      |(groupTangentConjugation I a : E →L[ℝ] E).det| * rightCoordinateDensity I L f p := by
  let C (q : F) := a * f q * a⁻¹
  let ψ := e.symm ∘ C
  have hC : ContMDiff 𝓘(ℝ, F) I ∞ C := (contMDiff_const.mul hf).mul contMDiff_const
  have hψ : ContDiffAt ℝ ∞ ψ p :=
    ((hs.contMDiffAt (e.open_target.mem_nhds hp)).comp p hC.contMDiffAt).contDiffAt
  have h : (f ∘ ψ) =ᶠ[𝓝 p] C := by
    filter_upwards [hC.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hp)]
      with q hq
    change f (e.symm (C q)) = C q
    rw [hfe (e.map_target hq), e.right_inv hq]
  have hm := hf.contMDiffAt (x := p) |>.mdifferentiableAt (by simp)
  have hy := hf.contMDiffAt (x := ψ p) |>.mdifferentiableAt (by simp)
  calc
    rightCoordinateDensity I L f (ψ p) * |(fderiv ℝ ψ p).det| =
        rightCoordinateDensity I L (f ∘ ψ) p :=
      (rightCoordinateDensity_comp I L hy (hψ.differentiableAt (by simp))).symm
    _ = rightCoordinateDensity I L C p := rightCoordinateDensity_eventuallyEq I L h
    _ = _ := rightCoordinateDensity_conjugation I L hm a

/-- Conjugation expressed as a time family of coordinate maps. -/
def coordinateConjugationFamily (a : ℝ → G) (z : ℝ × F) : F :=
  e.symm (a z.1 * f z.2 * (a z.1)⁻¹)

variable [FiniteDimensional ℝ F]

include he hs hf hfe in
/-- If the adjoint determinant has absolute value one, all infinitesimal
conjugation fields preserve the right coordinate density. -/
theorem hasZeroWeightedDivergence_rightCoordinateDensity (L : F ≃L[ℝ] E)
    (had : ∀ a : G, |(groupTangentConjugation I a : E →L[ℝ] E).det| = 1)
    (X : GroupLieAlgebra I G) :
    HasZeroWeightedDivergence ⟨e.source, e.open_source⟩ (rightCoordinateDensity I L f)
      (coordinateConjugationField I e X) := by
  intro p hp
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e he hs hfe
  obtain ⟨a, ha, ha0, haD⟩ :=
    exists_coordinate_identityCurve I hf (hloc ⟨p, hp⟩) (X : E)
  let C (z : ℝ × F) := a z.1 * f z.2 * (a z.1)⁻¹
  let U := C ⁻¹' e.target
  let φ := coordinateConjugationFamily e (f := f) a
  have ha' : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ (fun z : ℝ × F ↦ a z.1) :=
    ha.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × F → ℝ)).contMDiff
  have hC : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ C :=
    (ha'.mul (hf.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × F → F)).contMDiff)).mul ha'.inv
  have hU : IsOpen U := e.open_target.preimage hC.continuous
  have hC₀ (q : F) : C (0, q) = f q := by simp [C, ha0]
  have hmem {q : F} (hq : q ∈ e.source) : ((0 : ℝ), q) ∈ U := by
    change C (0, q) ∈ e.target
    rw [hC₀, hfe hq]
    exact e.map_source hq
  have hφ : ContDiffOn ℝ ∞ φ U :=
    (hs.comp hC.contMDiffOn (fun _ hz ↦ hz)).contDiffOn
  have hφ₀ : (fun q ↦ φ (0, q)) =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    change e.symm (C (0, q)) = q
    rw [hC₀, hfe hq, e.left_inv hq]
  have hV : coordinateConjugationField I e X =ᶠ[𝓝 p] localFlowVelocity φ := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    let c (g : G) := g * e q * g⁻¹
    have hc : ContMDiff I I ∞ c := (contMDiff_id.mul contMDiff_const).mul contMDiff_id.inv
    have hc₀ : c (a 0) = e q := by simp [c, ha0]
    have hcD : HasMFDerivAt I I c (a 0) (mfderiv I I c 1) := by
      rw [ha0]
      exact (hc.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have heD : HasMFDerivAt I 𝓘(ℝ, F) e.symm (c (a 0))
        (mfderiv I 𝓘(ℝ, F) e.symm (e q)) := by
      rw [hc₀]
      exact ((hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hq))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    have h₁ := (heD.comp 0 (hcD.comp 0 haD)).hasFDerivAt.hasDerivAt
    have ht : HasDerivAt (fun t : ℝ ↦ (t, q)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
    have h₂ := ((hφ.contDiffAt (hU.mem_nhds (hmem hq))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt 0 ht
    have heq : e.symm ∘ c ∘ a = fun t ↦ φ (t, q) := by
      funext t
      change e.symm (a t * e q * (a t)⁻¹) = e.symm (a t * f q * (a t)⁻¹)
      rw [hfe hq]
    rw [heq] at h₁
    have hh := h₁.unique h₂
    change mfderiv I 𝓘(ℝ, F) e.symm (e q) (mfderiv I I c 1
      (((ContinuousLinearMap.id ℝ ℝ).smulRight X) 1)) = localFlowVelocity φ q at hh
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply, one_smul] at hh
    exact hh
  let ρ := rightCoordinateDensity I L f
  have hρ : ContDiffAt ℝ 1 ρ p :=
    ((contDiffOn_rightCoordinateDensity I L hf hloc).contDiffAt
      (e.open_source.mem_nhds hp)).of_le (by simp)
  have hpres : (fun t ↦ ρ (φ (t, p)) * |(fderiv ℝ (fun q ↦ φ (t, q)) p).det|) =ᶠ[𝓝 0]
      fun _ ↦ ρ p := by
    have ht : Continuous (fun t : ℝ ↦ (t, p)) := continuous_id.prodMk continuous_const
    filter_upwards [ht.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmem hp))] with t ht
    have hc := rightCoordinateDensity_conjugation_in_coordinates I e hs hf hfe L (a t) ht
    rw [had, one_mul] at hc
    exact hc
  exact weightedDivergence_eq_zero_of_localDensityPreservation hU (hmem hp) hφ hφ₀ hρ hV hpres

end Langlands.Archimedean
