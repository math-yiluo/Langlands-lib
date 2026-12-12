import Langlands.Representation.Archimedean.ConjugationInvariantCoordinateDensity
import Langlands.Representation.Archimedean.HarishChandraExponentialDifferential
import Langlands.Representation.Archimedean.LeftRegularCoordinateField

noncomputable section

open Filter Function Set
open scoped ContDiff Manifold Topology

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold Langlands.HarmonicAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

/-- Left translation changes the right coordinate density by the
    absolute adjoint determinant. -/
theorem rightCoordinateDensity_mul_left (L : F ≃L[ℝ] E) {f : F → G} {p : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f p) (a : G) :
    rightCoordinateDensity I L (fun q => a * f q) p =
      |(groupTangentConjugation I a : E →L[ℝ] E).det| * rightCoordinateDensity I L f p := by
  let C (q : F) := a * f q * a⁻¹
  have heq : (fun q => a * f q) = fun q => C q * a := by
    funext q
    simp [C, mul_assoc]
  rw [heq, rightCoordinateDensity_mul_right]
  exact rightCoordinateDensity_conjugation I L hf a

variable (e : OpenPartialHomeomorph F G)
  (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)
  {f : F → G} (hf : ContMDiff 𝓘(ℝ, F) I ∞ f) (hfe : EqOn f e e.source)

include hs hf hfe in
private theorem rightCoordinateDensity_mul_left_in_coordinates (L : F ≃L[ℝ] E)
    {p : F} (a : G) (hp : a * f p ∈ e.target) :
    rightCoordinateDensity I L f (e.symm (a * f p)) *
        |(fderiv ℝ (fun q => e.symm (a * f q)) p).det| =
      |(groupTangentConjugation I a : E →L[ℝ] E).det| * rightCoordinateDensity I L f p := by
  let C (q : F) := a * f q
  let ψ := e.symm ∘ C
  have hC : ContMDiff 𝓘(ℝ, F) I ∞ C := contMDiff_const.mul hf
  have hψ : ContDiffAt ℝ ∞ ψ p :=
    ((hs.contMDiffAt (e.open_target.mem_nhds hp)).comp p hC.contMDiffAt).contDiffAt
  have heq : f ∘ ψ =ᶠ[𝓝 p] C := by
    filter_upwards [hC.continuous.continuousAt.preimage_mem_nhds (e.open_target.mem_nhds hp)]
      with q hq
    change f (e.symm (C q)) = C q
    rw [hfe (e.map_target hq), e.right_inv hq]
  calc
    _ = rightCoordinateDensity I L (f ∘ ψ) p :=
      (rightCoordinateDensity_comp I L (hf.mdifferentiable (by simp) (ψ p))
        (hψ.differentiableAt (by simp))).symm
    _ = rightCoordinateDensity I L C p := rightCoordinateDensity_eventuallyEq I L heq
    _ = _ := rightCoordinateDensity_mul_left I L (hf.mdifferentiable (by simp) p) a

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

/-- The left regular flow, expressed in the given coordinates. -/
def leftRegularCoordinateFlow (f : F → G) (X : E) (p : ℝ × F) : F :=
  e.symm ((boundarylessExponential I (p.1 • X))⁻¹ * f p.2)

include he hs hf hfe in
/-- Left regular coordinate fields preserve the right coordinate density
    when the adjoint determinant has absolute value one. -/
theorem hasZeroWeightedDivergence_coordinateLeftRegularField (L : F ≃L[ℝ] E)
    (had : ∀ a : G, |(groupTangentConjugation I a : E →L[ℝ] E).det| = 1)
    (X : GroupLieAlgebra I G) :
    HasZeroWeightedDivergence ⟨e.source, e.open_source⟩ (rightCoordinateDensity I L f)
      (coordinateLeftRegularField I e X) := by
  intro p hp
  let X₀ : E := X
  let s : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight X₀
  let a := boundarylessExponential (G := G) I ∘ s
  have ha := (contMDiff_boundarylessExponential (G := G) I).comp s.contDiff.contMDiff
  have ha₀ : a 0 = 1 := by
    change boundarylessExponential I (s 0) = (1 : G)
    rw [map_zero, boundarylessExponential_zero]
  have haD : HasMFDerivAt 𝓘(ℝ, ℝ) I a 0 s := by
    have heD : HasMFDerivAt 𝓘(ℝ, E) I (boundarylessExponential (G := G) I) (s 0)
        (ContinuousLinearMap.id ℝ E) := by
      rw [map_zero]
      exact hasMFDerivAt_boundarylessExponential_zero I
    exact (heD.comp 0 s.hasFDerivAt.hasMFDerivAt).congr_mfderiv (ContinuousLinearMap.id_comp _)
  let C (z : ℝ × F) := (a z.1)⁻¹ * f z.2
  let U := C ⁻¹' e.target
  let φ := leftRegularCoordinateFlow I e f X₀
  have ha' : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ (fun z : ℝ × F => a z.1) :=
    ha.comp (contDiff_fst : ContDiff ℝ ∞ (Prod.fst : ℝ × F → ℝ)).contMDiff
  have hC : ContMDiff 𝓘(ℝ, ℝ × F) I ∞ C :=
    ha'.inv.mul (hf.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × F → F)).contMDiff)
  have hU : IsOpen U := e.open_target.preimage hC.continuous
  have hC₀ (q : F) : C (0, q) = f q := by simp [C, ha₀]
  have hmem {q : F} (hq : q ∈ e.source) : ((0 : ℝ), q) ∈ U := by
    change C (0, q) ∈ e.target
    rw [hC₀, hfe hq]
    exact e.map_source hq
  have hφ : ContDiffOn ℝ ∞ φ U :=
    (hs.comp hC.contMDiffOn (fun _ hz => hz)).contDiffOn
  have hφ₀ : (fun q => φ (0, q)) =ᶠ[𝓝 p] id := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    change e.symm (C (0, q)) = q
    rw [hC₀, hfe hq, e.left_inv hq]
  have hV : coordinateLeftRegularField I e X =ᶠ[𝓝 p] localFlowVelocity φ := by
    filter_upwards [e.open_source.mem_nhds hp] with q hq
    let c (g : G) := g⁻¹ * e q
    have hc : ContMDiff I I ∞ c := (contMDiff_inv I ∞).mul contMDiff_const
    have hc₀ : c (a 0) = e q := by simp [c, ha₀]
    have hcD : HasMFDerivAt I I c (a 0) (mfderiv I I c 1) := by
      rw [ha₀]
      exact (hc.contMDiffAt.mdifferentiableAt (by simp)).hasMFDerivAt
    have heD : HasMFDerivAt I 𝓘(ℝ, F) e.symm (c (a 0))
        (mfderiv I 𝓘(ℝ, F) e.symm (e q)) := by
      rw [hc₀]
      exact ((hs.contMDiffAt (e.open_target.mem_nhds (e.map_source hq))).mdifferentiableAt
        (by simp)).hasMFDerivAt
    let M : ℝ →L[ℝ] F :=
      (mfderiv I 𝓘(ℝ, F) e.symm (e q)).comp ((mfderiv I I c 1).comp s)
    have hFD : HasFDerivAt (e.symm ∘ c ∘ a) M 0 := (heD.comp 0 (hcD.comp 0 haD)).hasFDerivAt
    have h₁ := hFD.hasDerivAt
    have ht : HasDerivAt (fun t : ℝ => (t, q)) (1, 0) 0 :=
      (hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const (0 : ℝ) q)
    have h₂ := ((hφ.contDiffAt (hU.mem_nhds (hmem hq))).differentiableAt (by simp)).hasFDerivAt
      |>.comp_hasDerivAt 0 ht
    have heq : e.symm ∘ c ∘ a = fun t => φ (t, q) := by
      funext t
      change e.symm ((a t)⁻¹ * e q) = e.symm ((a t)⁻¹ * f q)
      rw [hfe hq]
    rw [heq] at h₁
    have hh := h₁.unique h₂
    change mfderiv I 𝓘(ℝ, F) e.symm (e q) (mfderiv I I c 1 (s 1)) = localFlowVelocity φ q at hh
    have hs₁ : s 1 = X₀ := one_smul ℝ X₀
    rw [hs₁] at hh
    exact hh
  let ρ := rightCoordinateDensity I L f
  have hloc := isLocalDiffeomorphOn_of_eqOn_openPartialHomeomorph I e he hs hfe
  have hρ : ContDiffAt ℝ 1 ρ p :=
    ((contDiffOn_rightCoordinateDensity I L hf hloc).contDiffAt
      (e.open_source.mem_nhds hp)).of_le (by simp)
  have hpres : (fun t => ρ (φ (t, p)) * |(fderiv ℝ (fun q => φ (t, q)) p).det|) =ᶠ[𝓝 0]
      fun _ => ρ p := by
    have ht : Continuous (fun t : ℝ => (t, p)) := continuous_id.prodMk continuous_const
    filter_upwards [ht.continuousAt.preimage_mem_nhds (hU.mem_nhds (hmem hp))] with t ht
    have hc := rightCoordinateDensity_mul_left_in_coordinates I e hs hf hfe L (a t)⁻¹ ht
    rw [had, one_mul] at hc
    exact hc
  exact weightedDivergence_eq_zero_of_localDensityPreservation hU (hmem hp) hφ hφ₀ hρ hV hpres

end Langlands.Archimedean
