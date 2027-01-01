import Langlands.Endoscopy.Weighted.FacetKPTamePositiveSplit
import Langlands.Endoscopy.Weighted.FacetKPTameLiftedLie
import Langlands.Geometry.Building.TameDescent.TameLiftedGroupsSplitProof

/-! # Positive-depth Lie comparison over a tame splitting field -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Langlands.Geometry.Building Langlands.LocalGalois.Separable
open Langlands.Geometry.Building.ParahoricBuildingData.LieFiltrationData
open Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel NNReal Pointwise

universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 450000
set_option maxRecDepth 3000
set_option synthInstance.maxHeartbeats 40000

open private LiftedLie.mem_lower LiftedLie.mem_upper from
  Langlands.Endoscopy.Weighted.FacetKPTameLiftedLie

attribute [local instance 2000] GenericLie.baseChange_isAffineHom

set_option maxHeartbeats 1600000 in
/-- Reflect membership at a positive depth for upper groups with a split maximal torus. -/
theorem kpLieTameDescentPositiveDepthSplit_of_liftedGroups
    (hgroups : TameLiftedGroupsSplitStatement.{u}) :
    KPLieTameDescentPositiveDepthSplitStatement.{u} := by
  intro 𝔅 hV hU F _ _ _ _ l _ _ _ _ _ _ _ hval e he hp G _ hG hsplit ρ hρ emb hemb
    hP hL hQ hLl y r hr X
  obtain ⟨aFL, tFlL, aKL, tFKL, hfin, hgal, hcyc, aAS, aAL, tAKL, tASL, hmod, hproj,
    hdeg, hord⟩ := exists_tameLiftedFields F l hval e he hp
  let K : Type u := inertiaFixedField F
  let L : Type u := inertiaFixedField l
  have ht : ¬ ringChar 𝓀[F] ∣ Nat.card (L ≃ₐ[K] L) := by
    rwa [IsGalois.card_aut_eq_finrank K L, hdeg]
  let B := 𝔅.datum F G hG
  let C := 𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)
  obtain ⟨g, x, rfl⟩ := (𝔅.buildingData F G hG).exists_smul_apartmentMap y
  obtain ⟨h, z, hz⟩ := (𝔅.baseChangeBuildingData F l G hG).exists_smul_apartmentMap
    (emb (g • B.base.apartmentMap x))
  let d : ℝ≥0 := ⟨r, hr.le⟩
  have hd : 0 < d := hr
  have hg := hgroups 𝔅 hV hU F l hval e he hp hdeg hord G hG hsplit ρ hρ emb hemb
    B.base.unramifiedApartmentLift.1 B.base.unramifiedApartmentLift.2
    C.base.unramifiedApartmentLift.1 C.base.unramifiedApartmentLift.2 g x h z hz.symm d hd
  have hmodels := LiftedLie.reflection ht B C hP hQ g x h z d (e * d) hg
    (GenericLie.baseChangeMap 𝒪[F] (fixedFieldIntegers F) K G X)
  have hlower := LiftedLie.mem_lower B hP x d hL g X
  have hupper := LiftedLie.mem_upper C hQ hLl h z (e * d) X
  have hLie := hlower.trans (hmodels.symm.trans hupper.symm)
  have hd' : ((e * d : ℝ≥0) : ℝ) = (e : ℝ) * r := by
    rw [NNReal.coe_mul, NNReal.coe_natCast]
    rfl
  rw [hd', hz] at hLie
  exact hLie

/-- The torus comparison suffices for every point and every positive depth. -/
theorem kpLieTameDescentPositiveDepthSplit_of_splitWeilTorusDepth
    (htorus : SplitWeilTorusDepthStatement.{u}) :
    KPLieTameDescentPositiveDepthSplitStatement.{u} :=
  kpLieTameDescentPositiveDepthSplit_of_liftedGroups
    (tameLiftedGroupsSplit_of_splitWeilTorusDepth htorus)

/-- Positive-depth Lie descent for a tame extension splitting the upper group. -/
theorem kpLieTameDescentPositiveDepthSplit : KPLieTameDescentPositiveDepthSplitStatement.{u} :=
  kpLieTameDescentPositiveDepthSplit_of_liftedGroups tameLiftedGroupsSplit

end Langlands.Endoscopy.Weighted.Facet
