import Langlands.Geometry.Building.Admissible.ProductApartment
import Langlands.Geometry.Building.ValuationBuildingApartmentCharts

/-! # The projection of a product onto a factor on reduced buildings -/

set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

noncomputable section

universe u

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace

namespace Langlands.Geometry.Building

namespace KPApartmentData

variable {k : Type u} [Field k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}
  {i : T.toGrp ⟶ G} {j : U.toGrp ⟶ H}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
  [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom]
  [IsSeparated G.X.hom] [IsSeparated H.X.hom]
  [Mono j.hom.hom.left] [Mono (productTorusInclusion (T := T) (U := U) i j).hom.hom.left]
  (hT : IsSplitTorus T.toGrp) (hU : IsSplitTorus U.toGrp)

local notation "p" => rationalPoints.map (snd G H)
local notation "I" => productTorusInclusion (T := T) (U := U) (G := G) (H := H) i j

variable {ω : kˣ → ℝ}
  (D : KPApartmentData (S := CommGroupScheme.prod T U) (G := G ⊗ H)
    (productTorusInclusion (T := T) (U := U) i j) ω) (E : KPApartmentData j ω)
  (hE : productPushforward (i := i) (j := j) hT hU D = E)

local notation "a" => productApartmentProjection (i := i) (j := j) hT hU D E hE

/-- The second projection sends the sharp fixer of an apartment point into the sharp fixer
of its projected point. -/
theorem productApartmentProjection_sharpFixer (x : D.Apartment) :
    D.sharpFixer {x} ≤ (E.sharpFixer {a x}).comap p := by
  refine iSup_le fun α g hg => ?_
  rw [rootFixer_singleton] at hg
  change p g ∈ E.sharpFixer {a x}
  have hα := (Set.ext_iff.mp (relativeRoots_tensor (i := i) (j := j) hT hU) α.val).mp α.2
  rcases hα with ⟨b, hb, hba⟩ | ⟨b, hb, hba⟩
  · rw [← hba] at hg
    have h := relativeRootSubgroup_tensor_fst_comp_snd (i := i) (j := j) hT hb.1
      (D.filtration_le_rootGroupPoints _ _ _ hg)
    change p g = 1 at h
    rw [h]
    exact one_mem _
  · rw [← hba] at hg
    change g ∈ rootFiltration I x.val (CommGroupScheme.prodSnd T U ≫ b) 0 at hg
    rw [← image_rootFiltration_productPushforward (i := i) (j := j) hU x.val hb.1] at hg
    obtain ⟨u, hu, rfl⟩ := hg
    rw [inrPoints, map_prodInr_snd]
    apply E.rootFixer_le_sharpFixer ⟨b, hb⟩ {a x}
    rw [rootFixer_singleton]
    exact hu

/-- On the quotient description, project both the group point and the apartment point. -/
def productBuildingProjection : D.ReducedBuilding → E.ReducedBuilding :=
  Quotient.map' (fun z : rationalPoints (G ⊗ H) × D.Apartment => (p z.1, a z.2)) (by
    intro z w hzw
    obtain ⟨n, hn, hmem⟩ := hzw
    refine ⟨productNormalizerSnd hT n, ?_, ?_⟩
    · rw [← productApartmentProjection_smul (i := i) (j := j) hT hU D E hE, hn]
    · change (p z.1)⁻¹ * p w.1 * p n.val ∈ E.sharpFixer {a z.2}
      simpa only [Subgroup.mem_comap, map_mul, map_inv] using
        productApartmentProjection_sharpFixer hT hU D E hE z.2 hmem)

theorem productBuildingProjection_mk (g : rationalPoints (G ⊗ H)) (x : D.Apartment) :
    productBuildingProjection hT hU D E hE (ApartmentQuotient.mk D.sharpFixerFamily (g, x)) =
      ApartmentQuotient.mk E.sharpFixerFamily (p g, a x) := rfl

/-- On the base apartment the building projection is represented by the affine projection. -/
theorem productBuildingProjection_apartmentMap (x : D.Apartment) :
    productBuildingProjection hT hU D E hE (D.apartmentMap x) = E.apartmentMap (a x) := by
  rw [apartmentMap, ApartmentQuotient.apartment, productBuildingProjection_mk, map_one]
  rfl

/-- The building projection intertwines the group actions along the second projection. -/
theorem productBuildingProjection_smul (g : rationalPoints (G ⊗ H)) (x : D.ReducedBuilding) :
    productBuildingProjection hT hU D E hE (g • x) =
      p g • productBuildingProjection hT hU D E hE x := by
  induction x using ApartmentQuotient.ind with
  | h h y =>
    change productBuildingProjection hT hU D E hE
        (g • ApartmentQuotient.mk D.sharpFixerFamily (h, y)) =
      p g • productBuildingProjection hT hU D E hE (ApartmentQuotient.mk D.sharpFixerFamily (h, y))
    rw [ApartmentQuotient.smul_mk, productBuildingProjection_mk, productBuildingProjection_mk,
      ApartmentQuotient.smul_mk, map_mul]

/-- Both the point projection and the affine apartment projection are surjective. -/
theorem productBuildingProjection_surjective :
    Function.Surjective (productBuildingProjection hT hU D E hE) := by
  intro z
  obtain ⟨g, y, rfl⟩ := E.exists_smul_apartmentMap z
  obtain ⟨x, rfl⟩ := productApartmentProjection_surjective hT hU D E hE y
  refine ⟨inrPoints G H g • D.apartmentMap x, ?_⟩
  rw [productBuildingProjection_smul, productBuildingProjection_apartmentMap,
    inrPoints, map_prodInr_snd]

end KPApartmentData

namespace ValuationBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom (G ⊗ H).X.hom]
  (B : ValuationBuildingData G) (E : ValuationBuildingData H)

/-- Uniqueness of the omega-compatible class identifies the pushed-forward apartment with
the target apartment. -/
theorem productPushforward_eq [Smooth G.X.hom] [Smooth H.X.hom] [Smooth (G ⊗ H).X.hom]
    [IsSeparated G.X.hom]
    [Mono (productTorusInclusion B.i E.i).hom.hom.left]
    (D : KPApartmentData (productTorusInclusion B.i E.i) (localFieldOrder F))
    (C : CentralizerDatum (productTorusInclusion B.i E.i)) (hD : D.IsOmegaCompatible C) :
    D.productPushforward B.isMaximalSplitTorus.1.1 E.isMaximalSplitTorus.1.1 = E.apartment := by
  apply omegaCompatibleApartmentUniqueness F H E.isConnectedReductive E.S E.i
    E.isMaximalSplitTorus E.centralizer
  · exact hD.productPushforward B.isMaximalSplitTorus.1.1 E.isMaximalSplitTorus.1.1
  · exact E.isOmegaCompatible

end ValuationBuildingData

end Langlands.Geometry.Building
