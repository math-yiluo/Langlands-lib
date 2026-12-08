import Langlands.Analysis.ManifoldChartDistribution
import Langlands.Analysis.SmoothChartTestPullback
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-! # Transport of a distribution to smooth local coordinates -/

noncomputable section

open Function Set Filter TopologicalSpace
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.ManifoldTestFunction

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  (x : M) (e : OpenPartialHomeomorph F M)
  (he : e.target ⊆ (extChartAt I x).source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)

private def extendedHomeomorph : OpenPartialHomeomorph M E where
  toPartialEquiv := extChartAt I x
  open_source := isOpen_extChartAt_source x
  open_target := isOpen_extChartAt_target x
  continuousOn_toFun := continuousOn_extChartAt x
  continuousOn_invFun := continuousOn_extChartAt_symm x

private def coordinateChange : OpenPartialHomeomorph F E :=
  e.trans (extendedHomeomorph I x)

private def opensTarget (p : OpenPartialHomeomorph F E) : Opens E := ⟨p.target, p.open_target⟩

local notation "c" => extendedHomeomorph I x
local notation "a" => coordinateChange I x e

/-- The Euclidean test domain is restricted to the overlap with the extended chart. -/
def localCoordinateDomain : Opens F := ⟨(a).source, (a).open_source⟩

omit [NormedSpace ℝ F] [T2Space M] [IsManifold I ∞ M] in
include he in
/-- If the image lies inside the extended chart, the coordinate test domain is the
whole source. -/
theorem coe_localCoordinateDomain_eq_source : (localCoordinateDomain I x e : Set F) = e.source := by
  change (a).source = e.source
  rw [coordinateChange, OpenPartialHomeomorph.trans_source]
  exact inter_eq_left.mpr fun _ hz ↦ he (e.map_source hz)

omit [NormedSpace ℝ F] [T2Space M] [IsManifold I ∞ M] in
private theorem coordinateChange_target_le : opensTarget (a) ≤ openChartTarget I x := by
  intro z hz
  exact hz.1

omit [T2Space M] in
include hs in
private theorem contDiffOn_coordinateChange_symm : ContDiffOn ℝ ∞ (a).symm (a).symm.source := by
  change ContDiffOn ℝ ∞ (a).symm (a).target
  have h := (contMDiffOn_extChartAt_symm (I := I) (n := ∞) x).mono
    (show (a).target ⊆ (extChartAt I x).target from fun _ hz ↦ hz.1)
  exact (hs.comp h (fun _ hz ↦ hz.2)).contDiffOn

private def localCoordinatesTestCLM :
    𝓓(localCoordinateDomain I x e, ℂ) →L[ℂ] 𝓓(openChartTarget I x, ℂ) :=
  (TestFunction.monoCLM ℂ : 𝓓(opensTarget (a), ℂ) →L[ℂ] 𝓓(openChartTarget I x, ℂ)).comp
    (smoothChartTestPullback (a).symm (contDiffOn_coordinateChange_symm I x e hs))

/-- Extend a Euclidean test to the manifold using the inverse of `e` on its
image and zero outside that image. -/
def ofLocalCoordinates : 𝓓(localCoordinateDomain I x e, ℂ) →ₗ[ℂ] ManifoldTestFunction I M :=
  (ofOpenChartTest I x).comp (localCoordinatesTestCLM I x e hs).toLinearMap

include he in
theorem ofLocalCoordinates_apply_of_mem (g : 𝓓(localCoordinateDomain I x e, ℂ))
    {p : M} (hp : p ∈ e.target) :
    (ofLocalCoordinates I x e hs g : M → ℂ) p = g (e.symm p) := by
  have hp' : p ∈ (c).source := he hp
  have hpa : c p ∈ (a).target := by
    refine ⟨(c).map_source hp', ?_⟩
    change (c).symm (c p) ∈ e.target
    rwa [(c).left_inv hp']
  change (ofOpenChartTest I x (localCoordinatesTestCLM I x e hs g) : M → ℂ) p = _
  rw [ofOpenChartTest_apply, indicator_of_mem (he hp)]
  change localCoordinatesTestCLM I x e hs g (c p) = _
  unfold localCoordinatesTestCLM
  simp only [ContinuousLinearMap.comp_apply, TestFunction.monoCLM_apply,
    le_refl, coordinateChange_target_le I x e, true_and, ite_true]
  calc
    _ = g ((a).symm (c p)) :=
      smoothChartTestPullback_apply (a).symm (contDiffOn_coordinateChange_symm I x e hs) g hpa
    _ = g (e.symm p) := by
      change g (e.symm ((c).symm (c p))) = g (e.symm p)
      rw [(c).left_inv hp']

theorem ofLocalCoordinates_apply_of_notMem (g : 𝓓(localCoordinateDomain I x e, ℂ)) {p : M}
    (hp : p ∉ e.target) : (ofLocalCoordinates I x e hs g : M → ℂ) p = 0 := by
  change (ofOpenChartTest I x (localCoordinatesTestCLM I x e hs g) : M → ℂ) p = _
  rw [ofOpenChartTest_apply]
  by_cases hpc : p ∈ (extChartAt I x).source
  · rw [indicator_of_mem hpc]
    have hpc' : p ∈ (c).source := hpc
    have hpa : c p ∉ (a).target := by
      intro hz
      have h := hz.2
      change (c).symm (c p) ∈ e.target at h
      rw [(c).left_inv hpc'] at h
      exact hp h
    change localCoordinatesTestCLM I x e hs g (c p) = _
    unfold localCoordinatesTestCLM
    simp only [ContinuousLinearMap.comp_apply, TestFunction.monoCLM_apply,
      le_refl, coordinateChange_target_le I x e, true_and, ite_true]
    exact smoothChartTestPullback_apply_of_notMem (a).symm
      (contDiffOn_coordinateChange_symm I x e hs) g hpa
  · exact indicator_of_notMem hpc _

include he in
theorem tsupport_ofLocalCoordinates_subset (g : 𝓓(localCoordinateDomain I x e, ℂ)) :
    tsupport (ofLocalCoordinates I x e hs g : M → ℂ) ⊆ e '' tsupport (g : F → ℂ) := by
  have hclosed : IsClosed (e '' tsupport (g : F → ℂ)) :=
    (g.hasCompactSupport.image_of_continuousOn
      (e.continuousOn.mono fun _ hy ↦ (g.tsupport_subset hy).1)).isClosed
  apply closure_minimal _ hclosed
  intro p hp
  by_cases h : p ∈ e.target
  · refine ⟨e.symm p, subset_tsupport _ ?_, e.right_inv h⟩
    simpa only [mem_support, ofLocalCoordinates_apply_of_mem I x e he hs g h] using hp
  · exact (hp (ofLocalCoordinates_apply_of_notMem I x e hs g h)).elim

include he in
theorem mfderiv_ofLocalCoordinates (g : 𝓓(localCoordinateDomain I x e, ℂ)) {p : M}
    (hp : p ∈ e.target) :
    mfderiv I 𝓘(ℝ, ℂ) (ofLocalCoordinates I x e hs g : M → ℂ) p =
      (fderiv ℝ (g : F → ℂ) (e.symm p)).comp (mfderiv I 𝓘(ℝ, F) e.symm p) := by
  have heq : (ofLocalCoordinates I x e hs g : M → ℂ) =ᶠ[𝓝 p] (g : F → ℂ) ∘ e.symm := by
    filter_upwards [e.open_target.mem_nhds hp] with z hz
    exact ofLocalCoordinates_apply_of_mem I x e he hs g hz
  rw [heq.mfderiv_eq, mfderiv_comp p
    ((g.contDiff.contMDiff.contMDiffAt).mdifferentiableAt (by simp))
    ((hs.contMDiffAt (e.open_target.mem_nhds hp)).mdifferentiableAt (by simp)), mfderiv_eq_fderiv]
  rfl

variable {D : ManifoldTestFunction I M →ₗ[ℂ] ℂ}

/-- The continuous functional obtained by transporting tests from smooth local
coordinates to the manifold distribution. -/
def IsDistribution.localCoordinatesCLM (hD : IsDistribution D) :
    𝓓(localCoordinateDomain I x e, ℂ) →L[ℂ] ℂ :=
  (hD.chartCLM I x).comp (localCoordinatesTestCLM I x e hs)

@[simp] theorem IsDistribution.localCoordinatesCLM_apply (hD : IsDistribution D)
    (g : 𝓓(localCoordinateDomain I x e, ℂ)) :
    hD.localCoordinatesCLM I x e hs g = D (ofLocalCoordinates I x e hs g) := rfl

end Langlands.Analysis.ManifoldTestFunction
