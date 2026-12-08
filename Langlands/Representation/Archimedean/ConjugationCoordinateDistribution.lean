import Langlands.Analysis.ComplexDistributionRealTests
import Langlands.Analysis.ManifoldDistributionLocalCoordinates
import Langlands.HarmonicAnalysis.Distribution.SmoothVectorFieldTest
import Langlands.Representation.Archimedean.InfinitesimalConjugationInvariance
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-! # Conjugation-invariant distributions in smooth coordinates -/

noncomputable section

open Function Set Filter Bundle
open scoped ContDiff Distributions Manifold Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Analysis.ManifoldTestFunction Langlands.HarmonicAnalysis

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

omit [NormedAddCommGroup F] [NormedSpace ℝ F] in
/-- The tangent to conjugation varies smoothly along the base group element. -/
theorem contMDiff_conjugationTangent (X : GroupLieAlgebra I G) :
    ContMDiff I I.tangent ∞ (fun g : G ↦ (⟨g, conjugationTangent I X g⟩ : TangentBundle I G)) := by
  let k (p : G × G) := p.1 * p.2 * p.1⁻¹
  let s : G → TangentBundle I G := fun g ↦ TotalSpace.mk' E g 0
  let v : G → TangentBundle I G := fun _ ↦ TotalSpace.mk' E 1 X
  have hs : ContMDiff I I.tangent ∞ s := contMDiff_zeroSection _ _
  have hv : ContMDiff I I.tangent ∞ v := contMDiff_const
  have hprod : ContMDiff (I.tangent.prod I.tangent) (I.prod I).tangent ∞
      (equivTangentBundleProd I G I G).symm := contMDiff_equivTangentBundleProd_symm
  have hk : ContMDiff (I.prod I) I ∞ k :=
    (contMDiff_fst.mul contMDiff_snd).mul contMDiff_fst.inv
  have hT := hk.contMDiff_tangentMap (m := ∞) (by simp)
  convert (hT.comp hprod).comp (hv.prodMk hs) using 1
  funext g
  simp only [comp_apply, tangentMap, s, v]
  ext
  · simp [equivTangentBundleProd, k]
  · rw [mfderiv_prod_eq_add_apply (hk.mdifferentiable (by simp) _)]
    simp +instances [conjugationTangent, equivTangentBundleProd, k]

variable (e : OpenPartialHomeomorph F G)
  (he : ContMDiffOn 𝓘(ℝ, F) I ∞ e e.source)
  (hs : ContMDiffOn I 𝓘(ℝ, F) ∞ e.symm e.target)

/-- Pull back an infinitesimal conjugation vector field to the given coordinates. -/
def coordinateConjugationField (X : GroupLieAlgebra I G) (p : F) : F :=
  mfderiv I 𝓘(ℝ, F) e.symm (e p) (conjugationTangent I X (e p))

include he hs in
theorem contDiffOn_coordinateConjugationField (X : GroupLieAlgebra I G) :
    ContDiffOn ℝ ∞ (coordinateConjugationField I e X) e.source := by
  let V (g : G) : TangentBundle I G := ⟨g, conjugationTangent I X g⟩
  have hV : ContMDiff I I.tangent ∞ V := contMDiff_conjugationTangent I X
  have ht := hs.contMDiffOn_tangentMapWithin (m := ∞) (by simp) e.open_target.uniqueMDiffOn
  have h : ContMDiffOn 𝓘(ℝ, F) (𝓘(ℝ, F)).tangent ∞
      (tangentMapWithin I 𝓘(ℝ, F) e.symm e.target ∘ V ∘ e) e.source :=
    ht.comp (hV.comp_contMDiffOn he) (fun _ hz ↦ e.map_source hz)
  refine ((contMDiff_snd_tangentBundle_modelSpace F 𝓘(ℝ, F)).comp_contMDiffOn h).contDiffOn.congr
    (fun p hp ↦ ?_)
  change mfderiv I 𝓘(ℝ, F) e.symm (e p) (conjugationTangent I X (e p)) =
    mfderivWithin I 𝓘(ℝ, F) e.symm e.target (e p) (conjugationTangent I X (e p))
  rw [mfderivWithin_of_isOpen e.open_target (e.map_source hp)]

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E]
  (x : G) (hx : e.target ⊆ (extChartAt I x).source)
  {D : ManifoldTestFunction I G →ₗ[ℂ] ℂ}

include he hs hx in
/-- Transport to smooth local coordinates preserves the equation that the
distribution annihilates infinitesimal conjugation derivatives. -/
theorem IsConjugationInvariantDistribution.eval_coordinateConjugationField_eq_zero
    (hD : IsConjugationInvariantDistribution I D) (X : GroupLieAlgebra I G)
    (f : 𝓓(localCoordinateDomain I x e, ℂ)) :
    hD.1.localCoordinatesCLM I x e hs
      (smoothVectorFieldDerivativeTest
        ((contDiffOn_coordinateConjugationField I e he hs X).mono (fun _ h ↦ h.1)) f) = 0 := by
  let v := coordinateConjugationField I e X
  have hv : ContDiffOn ℝ ∞ v (localCoordinateDomain I x e) :=
    (contDiffOn_coordinateConjugationField I e he hs X).mono (fun _ h ↦ h.1)
  let a := ofLocalCoordinates I x e hs f
  let b := ofLocalCoordinates I x e hs (smoothVectorFieldDerivativeTest hv f)
  have ha : tsupport (a : G → ℂ) ⊆ e '' tsupport (f : F → ℂ) :=
    tsupport_ofLocalCoordinates_subset I x e hx hs f
  have htarget : e '' tsupport (f : F → ℂ) ⊆ e.target := by
    rintro _ ⟨z, hz, rfl⟩
    exact e.map_source (f.tsupport_subset hz).1
  obtain ⟨df, hdf, hder⟩ := hD.exists_conjugationDerivativeTest I x X a
    (ha.trans (htarget.trans hx))
  have heq : b = df := by
    apply Subtype.ext
    funext p
    by_cases hp : p ∈ e.target
    · rw [hder, mfderiv_ofLocalCoordinates I x e hx hs f hp]
      change (ofLocalCoordinates I x e hs (smoothVectorFieldDerivativeTest hv f) : G → ℂ) p = _
      rw [ofLocalCoordinates_apply_of_mem I x e hx hs _ hp, smoothVectorFieldDerivativeTest_apply]
      let W (g : G) : ℂ := fderiv ℝ (f : F → ℂ) (e.symm p)
        (mfderiv I 𝓘(ℝ, F) e.symm g (conjugationTangent I X g))
      change W (e (e.symm p)) = W p
      exact congrArg W (e.right_inv hp)
    · change (ofLocalCoordinates I x e hs (smoothVectorFieldDerivativeTest hv f) : G → ℂ) p = _
      rw [ofLocalCoordinates_apply_of_notMem I x e hs _ hp, hder]
      have hnot : p ∉ tsupport (a : G → ℂ) := fun h ↦ hp (htarget (ha h))
      have heq₀ : (a : G → ℂ) =ᶠ[𝓝 p] fun _ ↦ (0 : ℂ) := by
        filter_upwards [(isClosed_tsupport (f := (a : G → ℂ))).isOpen_compl.mem_nhds hnot] with q hq
        exact image_eq_zero_of_notMem_tsupport hq
      rw [heq₀.mfderiv_eq, mfderiv_const]
      rfl
  rw [IsDistribution.localCoordinatesCLM_apply]
  change D b = 0
  rwa [heq]

include he hs hx in
theorem IsConjugationInvariantDistribution.eval_coordinateConjugationField_realTests_eq_zero
    (hD : IsConjugationInvariantDistribution I D) (X : GroupLieAlgebra I G)
    (f : 𝓓(localCoordinateDomain I x e, ℝ)) :
    complexDistributionRealTests (hD.1.localCoordinatesCLM I x e hs)
      (smoothVectorFieldDerivativeTest
        ((contDiffOn_coordinateConjugationField I e he hs X).mono (fun _ h ↦ h.1)) f) = 0 := by
  let V := coordinateConjugationField I e X
  have hV : ContDiffOn ℝ ∞ V (localCoordinateDomain I x e) :=
    (contDiffOn_coordinateConjugationField I e he hs X).mono (fun _ h ↦ h.1)
  let A : 𝓓(localCoordinateDomain I x e, ℝ) →L[ℝ] 𝓓(localCoordinateDomain I x e, ℂ) :=
    TestFunction.postcompCLM Complex.ofRealCLM
  have h : A (smoothVectorFieldDerivativeTest hV f) = smoothVectorFieldDerivativeTest hV (A f) := by
    ext p
    change Complex.ofRealCLM (fderiv ℝ (f : F → ℝ) p (V p)) =
      fderiv ℝ (Complex.ofRealCLM ∘ (f : F → ℝ)) p (V p)
    rw [fderiv_comp p Complex.ofRealCLM.differentiableAt (f.contDiff.differentiable (by simp) p),
      Complex.ofRealCLM.fderiv]
    rfl
  rw [complexDistributionRealTests_apply]
  change hD.1.localCoordinatesCLM I x e hs (A (smoothVectorFieldDerivativeTest hV f)) = 0
  rw [h]
  exact hD.eval_coordinateConjugationField_eq_zero I e he hs x hx X (A f)

end Langlands.Archimedean
