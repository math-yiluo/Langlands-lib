import Langlands.Shimura.PEL.HarrisTaylorCMUnitaryPairCohomology
import Langlands.Shimura.Unitary.SimilitudeAdelicEnveloping
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft

/-! # Archimedean unitary curves in the similitude group -/

noncomputable section

open NumberField CategoryTheory AlgebraicGeometry
open scoped Classical TensorProduct CategoryTheory.MonObj Manifold Topology Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Shimura.CentralSimpleUnitaryData

open Langlands.Global Langlands.GroupScheme AdelicGroupPoints
open Langlands.Archimedean

variable {E F A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [Algebra.IsQuadraticExtension E F] [Ring A] [Algebra F A] [Algebra E A]
  [IsScalarTower E F A] [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G" => D.rationalGroupScheme
local notation "U" => D.rationalUnitaryGroupScheme
local notation "J" => harrisArchimedeanInvolution n (E →+* ℝ) C.distinguished
local notation "iR" => RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv
local notation "rR" => AdelicWeilRestriction.realRatCompletion

/-- The unitary chart with values in the infinite adelic factor. -/
def unitaryInfiniteAdelic : (J).unitary →* InfiniteAdelicGroupPoints ℚ U :=
  ((U).affinePointMap (CommAlgCat.ofHom ((iR).toAlgEquiv.toAlgHom.comp (rR).symm.toAlgHom))).comp
    (D.unitaryArchimedeanChartEquiv C).symm.toMonoidHom

set_option maxHeartbeats 900000 in
theorem ofInfinite_unitaryInfiniteAdelic (k : (J).unitary) :
    ofInfinite ℚ U (D.unitaryInfiniteAdelic C k) = D.unitaryArchimedeanAdelic C k := by
  let p := (D.unitaryArchimedeanChartEquiv C).symm k
  change ofInfinite ℚ U _ = ofPlace ℚ U (.inl Rat.infinitePlace) p
  apply ext_atPlace ℚ U
  rintro (v | v)
  · have hv : v = Rat.infinitePlace := Subsingleton.elim _ _
    subst v
    rw [atPlace_ofPlace_same]
    let ev : InfiniteAdeleRing ℚ →ₐ[ℚ] Rat.infinitePlace.Completion :=
      { toFun := fun a => a Rat.infinitePlace
        map_zero' := rfl
        map_one' := rfl
        map_add' := fun _ _ => rfl
        map_mul' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    let fst := CommAlgCat.ofHom
      (AlgHom.fst ℚ (InfiniteAdeleRing ℚ) (IsDedekindDomain.FiniteAdeleRing (𝓞 ℚ) ℚ))
    have hproj (x : AdelicGroupPoints ℚ U) :
        atPlace ℚ U (.inl Rat.infinitePlace) x =
          (U).affinePointMap (CommAlgCat.ofHom ev) (infinite ℚ U x) := by
      exact DFunLike.congr_fun ((U).affinePointMap_comp fst (CommAlgCat.ofHom ev)) x
    rw [hproj, infinite_ofInfinite]
    let lift := CommAlgCat.ofHom ((iR).toAlgEquiv.toAlgHom.comp (rR).symm.toAlgHom)
    change (((U).affinePointMap (CommAlgCat.ofHom ev)).comp ((U).affinePointMap lift)) p = p
    rw [← affinePointMap_comp]
    have he : lift ≫
        CommAlgCat.ofHom ev = 𝟙 (CommAlgCat.of ℚ Rat.infinitePlace.Completion) := by
      apply CommAlgCat.hom_ext
      apply AlgHom.ext
      intro z
      change (iR ((rR).symm z)) Rat.infinitePlace = z
      rw [RationalRealAdelicPoints.infiniteRealContinuousAlgEquiv_apply,
        RationalRealAdelicPoints.infiniteRealAlgebraMap_apply_infinitePlace, AlgEquiv.apply_symm_apply]
    rw [he, affinePointMap_id, MonoidHom.id_apply]
  · rw [atPlace_ofPlace_of_ne _ _ _ _ (by simp)]
    change atFinitePlace ℚ U v (ofInfinite ℚ U _) = 1
    rw [atFinitePlace_eq_finite, finite_ofInfinite, map_one]

local notation "B" => CommAlgCat.of ℚ (InfiniteAdeles ℚ)

/-- The inclusion from the infinite unitary factor is the pullback of the matrix
inclusion through the real similitude chart. -/
theorem infiniteAdelicPointsContinuousEquiv_unitaryInfiniteAdelic (k : (J).unitary) :
    D.infiniteAdelicPointsContinuousEquiv
      ((U).affinePointsTarget D.rationalUnitaryInclusion B (D.unitaryInfiniteAdelic C k)) =
      (D.realChartHomeomorph C).symm ((J).unitaryInclusion k) := by
  let p := (D.unitaryArchimedeanChartEquiv C).symm k
  let Bc := CommAlgCat.of ℚ Rat.infinitePlace.Completion
  let Br := CommAlgCat.of ℚ ℝ
  let lift : Bc ⟶ B := CommAlgCat.ofHom ((iR).toAlgEquiv.toAlgHom.comp (rR).symm.toAlgHom)
  let q := (U).affinePointsTarget D.rationalUnitaryInclusion Bc p
  have hq : (U).affinePointsTarget D.rationalUnitaryInclusion B
      ((U).affinePointMap lift p) = (G).affinePointMap lift q :=
    (DFunLike.congr_fun ((U).affinePointsTarget_naturality D.rationalUnitaryInclusion lift) p).symm
  change D.infiniteAdelicPointsContinuousEquiv ((U).affinePointsTarget _ B ((U).affinePointMap lift p)) = _
  rw [hq]
  apply (D.realChartHomeomorph C).injective
  rw [ContinuousMulEquiv.apply_symm_apply, D.realChartHomeomorph_apply]
  have he (x : InfiniteAdelicGroupPoints ℚ G) :
      D.infiniteAdelicPointsContinuousEquiv x =
        D.rationalAffinePointsEquiv Br
          ((G).affinePointMap (CommAlgCat.ofHom (iR).symm.toAlgEquiv.toAlgHom) x) := by
    exact (D.rationalAffinePointsEquiv_naturality
      (CommAlgCat.ofHom (iR).symm.toAlgEquiv.toAlgHom) x).symm
  rw [he]
  change (C.realSimilitudesEquiv D.totallyRealBasis)
    (D.rationalAffinePointsEquiv Br
      (((G).affinePointMap (CommAlgCat.ofHom (iR).symm.toAlgEquiv.toAlgHom)).comp
        ((G).affinePointMap lift) q)) = _
  rw [← affinePointMap_comp]
  have hcomp : lift ≫ CommAlgCat.ofHom (iR).symm.toAlgEquiv.toAlgHom =
      CommAlgCat.ofHom (rR).symm.toAlgHom := by
    ext z
    exact (iR).symm_apply_apply ((rR).symm z)
  rw [hcomp]
  have hchart : D.unitaryRealChartEquiv C (D.unitaryArchimedeanPointsEquiv p) = k :=
    (D.unitaryArchimedeanChartEquiv C).apply_symm_apply k
  rw [← hchart, D.unitaryRealChartEquiv_inclusion, D.unitaryArchimedeanPointsEquiv_eq]
  apply congrArg (C.realSimilitudesEquiv D.totallyRealBasis)
  simpa only [unitaryRealPointsEquiv, affinePointsTarget_apply, q,
    affinePointMap_apply, Category.assoc] using
    (D.rationalUnitaryAffinePointsEquiv_inclusion Br
      ((U).affinePointMap (CommAlgCat.ofHom (rR).symm.toAlgHom) p)).symm

private theorem hasDerivAt_through_manifold_realization
    {L M P W : Type*} [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
    [TopologicalSpace M] [ChartedSpace L M]
    [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup W] [NormedSpace ℝ W]
    {f : M → P} {o : M → W} {curve : ℝ → M} {x : M}
    (X : TangentSpace 𝓘(ℝ, L) x)
    (hf : MDifferentiableAt 𝓘(ℝ, L) 𝓘(ℝ, P) f x)
    (hfi : Function.Injective (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, P) f x))
    (ho : MDifferentiableAt 𝓘(ℝ, L) 𝓘(ℝ, W) o x)
    (h0 : curve 0 = x) (hc : ContinuousAt curve 0)
    (hcurve : HasDerivAt (f ∘ curve) (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, P) f x X) 0) :
    HasDerivAt (o ∘ curve) (mfderiv 𝓘(ℝ, L) 𝓘(ℝ, W) o x X) 0 := by
  let e := extChartAt 𝓘(ℝ, L) x
  let f' : L →L[ℝ] P := mfderiv 𝓘(ℝ, L) 𝓘(ℝ, P) f x
  let o' : L →L[ℝ] W := mfderiv 𝓘(ℝ, L) 𝓘(ℝ, W) o x
  have hdf : HasFDerivAt (f ∘ e.symm) f' (e (curve 0)) := by
    have h := hf.differentiableWithinAt_writtenInExtChartAt
    rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h
    rw [h0, show f' = fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, L) 𝓘(ℝ, P) x f) (e x) by
      simpa only [f', modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ] using
        hf.mfderiv_abuse]
    simpa only [e, writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe,
      Function.id_comp] using h.hasFDerivAt
  have hdo : HasFDerivAt (o ∘ e.symm) o' (e (curve 0)) := by
    have h := ho.differentiableWithinAt_writtenInExtChartAt
    rw [modelWithCornersSelf_coe, Set.range_id, differentiableWithinAt_univ] at h
    rw [h0, show o' = fderiv ℝ (writtenInExtChartAt 𝓘(ℝ, L) 𝓘(ℝ, W) x o) (e x) by
      simpa only [o', modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ] using
        ho.mfderiv_abuse]
    simpa only [e, writtenInExtChartAt, extChartAt_self_eq, modelWithCornersSelf_coe,
      Function.id_comp] using h.hasFDerivAt
  have hce : ContinuousAt (e ∘ curve) 0 :=
    ((continuousAt_extChartAt x : ContinuousAt e x).comp_of_eq hc h0)
  have he : e.symm ∘ (e ∘ curve) =ᶠ[𝓝 0] curve := by
    have hsrc : ∀ᶠ t in 𝓝 0, curve t ∈ e.source :=
      hc.tendsto.eventually (h0 ▸ extChartAt_source_mem_nhds (I := 𝓘(ℝ, L)) x)
    exact hsrc.mono fun t ht => e.left_inv ht
  have hi : Topology.IsEmbedding f' :=
    (LinearMap.isClosedEmbedding_of_injective (f := f'.toLinearMap)
      (LinearMap.ker_eq_bot.mpr hfi)).isEmbedding
  have hcurve' : HasFDerivAt (f ∘ curve) (f'.comp (ContinuousLinearMap.toSpanSingleton ℝ X)) 0 := by
    rw [ContinuousLinearMap.comp_toSpanSingleton]
    exact hcurve.hasFDerivAt
  have hd : HasDerivAt (e ∘ curve) X 0 :=
    by simpa only [ContinuousLinearMap.toSpanSingleton_apply_one] using
      (HasFDerivAt.of_comp_of_isEmbedding hce hdf hi hcurve' (he.fun_comp f)).hasDerivAt
  exact (hdo.comp_hasDerivAt 0 hd).congr_of_eventuallyEq (he.fun_comp o).symm

variable {d : ℕ} (hsmooth : SmoothOfRelativeDimension d D.rationalGroupScheme.X.hom)
local notation "L" => InfiniteAdelicGroupPoints.smoothModel ℚ d

set_option maxHeartbeats 1500000 in
/-- The derivative of a smooth orbit along a charted unitary tangent curve is the
similitude infinitesimal action of the included tangent. -/
theorem hasDerivAt_orbit_unitaryInfiniteAdelic
    {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
    (R : InfiniteAdelicGroupPoints ℚ G →* (W →L[ℂ] W)) (w : W)
    (curve : ℝ → (J).unitary) (X : HarrisUnitaryLieAlgebra n (E →+* ℝ))
    (hcurve : IsHarrisUnitaryTangent curve X) :
    let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
    let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hsmooth
    Langlands.Archimedean.IsSmoothVector 𝓘(ℝ, L) R w →
    ∃ Y : D.realLieAlgebra,
      D.complexLieChartEquiv C ((1 : ℂ) ⊗ₜ[ℝ] Y) =
        harrisUnitaryLieInclusion n (E →+* ℝ) X ∧
      HasDerivAt (fun t => R ((U).affinePointsTarget D.rationalUnitaryInclusion B
        (D.unitaryInfiniteAdelic C (curve t))) w)
        (Langlands.Archimedean.lieDerivative 𝓘(ℝ, L) R (D.adelicLieVector C hsmooth Y) w) 0 := by
  let := fun v : NumberField.InfinitePlace ℚ => InfinitePlaceGroupPoints.completionRCLike ℚ v
  let := InfiniteAdelicGroupPoints.smoothChartedSpace ℚ G hsmooth
  let I := 𝓘(ℝ, L)
  let M := D.realMatrixEquiv C
  dsimp only
  intro hw
  have : Fintype (E →+* ℝ) := Fintype.ofFinite _
  have hskew := (mem_harrisUnitaryLieModel_iff.mp hcurve.mem_lieModel)
  have hX : harrisUnitaryLieInclusion n (E →+* ℝ) X ∈
      harrisRealForm n (E →+* ℝ) C.distinguished := by
    change (0 : ℂ).im = 0 ∧ X.matrices + J X.matrices =
      algebraMap ℝ ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ) (0 : ℂ).re
    simp [hskew]
  rw [← D.complexLieChartEquiv_image_realForm C] at hX
  obtain ⟨_, ⟨Y, rfl⟩, hY⟩ := hX
  let Z := D.adelicLieVector C hsmooth Y
  refine ⟨Y, hY, ?_⟩
  · let c (t : ℝ) := (U).affinePointsTarget D.rationalUnitaryInclusion B
      (D.unitaryInfiniteAdelic C (curve t))
    have hc0 : c 0 = 1 := by
      simp only [c, hcurve.1, _root_.map_one]
    have hc (t : ℝ) : D.infiniteAdelicPointsContinuousEquiv (c t) =
        (D.realChartHomeomorph C).symm ((J).unitaryInclusion (curve t)) :=
      D.infiniteAdelicPointsContinuousEquiv_unitaryInfiniteAdelic C (curve t)
    have hcontcurve : ContinuousAt (fun t => (J).unitaryInclusion (curve t)) 0 := by
      apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
      change ContinuousAt (fun t => ((curve t).val, (1 : ℝˣ))) 0
      exact (Units.isOpenEmbedding_val.isEmbedding.isInducing.continuousAt_iff.mpr
        hcurve.hasDerivAt_matrix.continuousAt).prodMk continuousAt_const
    have hcont : ContinuousAt c 0 := by
      have h := D.infiniteAdelicPointsContinuousEquiv.symm.continuous.continuousAt.comp
        ((D.realChartHomeomorph C).symm.continuous.continuousAt.comp hcontcurve)
      convert h using 1
      funext t
      change c t = D.infiniteAdelicPointsContinuousEquiv.symm
        ((D.realChartHomeomorph C).symm ((J).unitaryInclusion (curve t)))
      rw [← hc t, ContinuousMulEquiv.symm_apply_apply]
    let f := D.infiniteRealizationHom M
    have he (t : ℝ) : f (c t) = harrisUnitaryMatrix (curve t) := by
      rw [D.infiniteRealizationHom_apply, hc]
      change M (M.symm (harrisUnitaryMatrix (curve t))) = harrisUnitaryMatrix (curve t)
      exact M.apply_symm_apply _
    have hz : mfderiv I 𝓘(ℝ, ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) f 1 Z =
        X.matrices := by
      change D.realizationTangent M hsmooth Z = _
      rw [D.realizationTangent_adelicLieVector]
      have h := congrArg HarrisLieAlgebra.matrices hY
      rwa [D.complexLieChartEquiv_tmul, one_smul, HarrisLieAlgebra.matrices_mk] at h
    have hd : HasDerivAt (f ∘ c) (mfderiv I
        𝓘(ℝ, ((E →+* ℝ) → Matrix (Fin n) (Fin n) ℂ)) f 1 Z) 0 := by
      rw [hz, show f ∘ c = _ from funext he]
      exact hcurve.hasDerivAt_matrix
    exact hasDerivAt_through_manifold_realization Z
      ((D.contMDiff_infiniteRealizationHom M hsmooth).mdifferentiableAt (by simp))
      (D.injective_realizationTangent M hsmooth) (hw.mdifferentiableAt (by simp))
      hc0 hcont hd

end Langlands.Shimura.CentralSimpleUnitaryData
