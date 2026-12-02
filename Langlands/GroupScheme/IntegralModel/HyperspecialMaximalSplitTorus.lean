import Langlands.GroupScheme.IntegralModel.LocalReductivity
import Langlands.GroupScheme.IntegralModel.UnramifiedSpecialStabilizerProof
import Langlands.GroupScheme.IntegralModel.UnramifiedIntegralPointAction
import Langlands.GroupScheme.Torus.HenselianSplitRank
import Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Rational.MinimalPseudoParabolicConjugacyAssembly
import Langlands.Geometry.Building.SpecialTorusExistenceProof
import Langlands.Geometry.Building.UnramifiedBuildingDescentReduction
import Langlands.Geometry.Building.UnramifiedApartmentDescentReduction
import Langlands.Geometry.Building.UnramifiedFixedPointSplitTorusProof
import Langlands.Geometry.Building.UnramifiedFixedSubsetIntegralTorus
import Langlands.Geometry.Building.GaloisApartmentQuotientAction
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction

/-! # A maximal split torus of a model with connected reductive special fibre -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable
open Langlands.Geometry.Building

namespace Langlands.GroupScheme.IntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}

/-- A model with connected reductive special fibre contains a closed split torus over
`𝒪[F]` whose generic fibre is a maximal split torus of `G` and whose special fibre is a
maximal split torus of the special fibre. -/
theorem exists_maximalSplitTorus_of_reductive_localField
    (hG : IsConnectedReductive G) (M : IntegralModel ↥𝒪[F] F G)
    (hM : IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group)) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (jS : S.toGrp ⟶ M.group),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup jS ∧
      IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map jS) ∧
      IsMaximalSplitTorus (M.genericTorusMap S jS) := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  -- a maximal split torus over `F` and a special torus containing it
  obtain ⟨S₁, iS₁, hS₁⟩ := exists_maximalSplitTorus G
  obtain ⟨T, iT, f, hf, hiTc, hiT⟩ := specialTorusExistence F G hG S₁ iS₁ hS₁
  have := mono_of_isMaximalSplitTorus hiT
  have hGK : IsConnectedReductive (baseChanged F (inertiaFixedField F) G) :=
    connectedReductiveFieldExtensionStatement F (inertiaFixedField F) G hG
  obtain ⟨D, C, h6⟩ := UnramifiedBuildingDescent.exists_omegaCompatible
    (unramifiedQuasiSplit_of_henselianDiscrete henselianDiscreteQuasiSplit)
    quasiSplitIntegerApartmentExistence iT hGK hiT
  have hD : KPApartmentData.GaloisStable F (inertiaFixedField F) iT D :=
    MaximalUnramified.galoisStable_of_isOmegaCompatible iT hiTc hGK hiT D C h6
  -- the special point of the model in the building over the maximal unramified field
  obtain ⟨x, -, hxM, hxu⟩ := unramifiedSpecialStabilizer F G hG M hM
    (UnramifiedBuildingDescent.buildingData iT hGK hiT D C h6)
  have hfixM : ∀ g ∈ M.baseChangeUnramified.integralPoints, g • x = x := by
    intro g hg
    rw [hxM] at hg
    exact ((UnramifiedBuildingDescent.buildingData iT hGK hiT D C h6).mem_oneStabilizer.mp
      hg).2
  -- the special point is fixed by the coefficient action
  have hxfix : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F,
      KPApartmentData.galoisQuotientAction F (inertiaFixedField F) iT D hD σ x = x := by
    intro σ
    apply hxu
    intro g hg
    let h := (rationalConjugate F (inertiaFixedField F) G σ).symm g
    have hgh : rationalConjugate F (inertiaFixedField F) G σ h = g :=
      MulEquiv.apply_symm_apply _ g
    have hh : h ∈ M.baseChangeUnramified.integralPoints :=
      (M.mem_baseChangeUnramified_integralPoints_rationalConjugate_iff σ h).mp
        (hgh ▸ hg)
    rw [← hgh]
    exact (KPApartmentData.galoisQuotientAction_smul_eq_iff F (inertiaFixedField F) iT D hD
      σ h x).mpr (hfixM h hh)
  -- a maximal split torus over `F` whose unramified units fix the special point
  obtain ⟨S', iS', hS', hunit⟩ :=
    unramifiedFixedPointSplitTorus F G hG T iT hiT D C h6 hD x hxfix
  have hZ : ∀ y ∈ ({x} : Set D.ReducedBuilding), IsFixedByUnramifiedTorusUnits F iS' y := by
    rintro y rfl
    exact hunit
  have hMfix : characterValuationKernel (MaximalUnramified.valuation F)
      (baseChanged F (inertiaFixedField F) G) ⊓
      fixingSubgroup (rationalPoints (baseChanged F (inertiaFixedField F) G))
        ({x} : Set D.ReducedBuilding) ≤ M.baseChangeUnramified.integralPoints := by
    rintro g ⟨hg1, hg2⟩
    rw [hxM]
    refine (UnramifiedBuildingDescent.buildingData iT hGK hiT D C h6).mem_oneStabilizer.mpr
      ⟨hg1, ?_⟩
    exact (mem_fixingSubgroup_iff _).mp hg2 x rfl
  let A := integralSplitTorusOfUnitFixedSubset iS' hS'.isSplitSubtorus M
    ({x} : Set D.ReducedBuilding) hZ hMfix
  have hAc : IsClosedSubgroup A.inclusion :=
    integralSplitTorusOfUnitFixedSubset_isClosedSubgroup iS' hS'.isSplitSubtorus M
      ({x} : Set D.ReducedBuilding) hZ hMfix
  have hgen : IsMaximalSplitTorus (M.genericTorusMap A.torus A.inclusion) := by
    have h := A.generic_comm
    change M.genericTorusMap A.torus A.inclusion = _ at h
    rw [h]
    exact IsMaximalSplitTorus.iso_comp
      (T' := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj A.torus)
      { hom := CommGroupScheme.groupHom A.genericIso.hom
        inv := CommGroupScheme.groupHom A.genericIso.inv
        hom_inv_id := congrArg CommGroupScheme.groupHom A.genericIso.hom_inv_id
        inv_hom_id := congrArg CommGroupScheme.groupHom A.genericIso.inv_hom_id } hS'
  have hred : IsReductive M.group := M.isReductive_of_reductive_localField hG hM
  let : Smooth M.group.X.hom := hred.smooth
  let : HenselianLocalRing ↥𝒪[F] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  have hres := isMaximalSplitTorus_residue_of_generic (K := F)
    (IsLocalRing.residue_surjective (R := ↥𝒪[F])) M.group (hG.of_iso M.genericIso)
    A.torus A.isSplit A.inclusion hAc
    ((IsMaximalSplitTorus.comp_iso_iff _ M.genericIso).mp hgen)
  exact ⟨A.torus, A.inclusion, A.isSplit, hAc, hres, hgen⟩

end Langlands.GroupScheme.IntegralModel
