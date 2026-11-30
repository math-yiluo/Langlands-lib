import Langlands.Group.TitsRankOneIndex
import Langlands.Group.TitsBorelChambers
import Langlands.Geometry.Building.BuildingChamberIncidence
import Langlands.Geometry.Building.BuildingFacetClosure
import Langlands.Geometry.Building.FullValidity.ChamberAxioms

/-! # Counting chambers through a facet with the Tits system

Under KP Axiom 4.1.9 (`ParahoricBuildingData.IsBuildingTitsSystem`), the facets of the reduced
building correspond to the admissible parabolic subgroups of `G(F)^0`, with the face relation
reversed. The chambers are the facets whose stabilizer is a conjugate of the Iwahori subgroup
(`IsBuildingTitsSystem.isChamber_iff_facetZeroStabilizer`). So the chambers above a facet `F`
correspond to the conjugates of the Iwahori subgroup contained in the stabilizer of `F`
(`IsBuildingTitsSystem.ncard_chambers_facetPrecedes`). When the stabilizer contains the Iwahori
subgroup itself, their number is the index of the Iwahori subgroup in it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise
open Langlands.GroupScheme Langlands.Group Langlands.Group.TitsSystem Langlands.Group.RelativeWeyl
open Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building.ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G} {Ca : Set P.Apartment} {W : Type u} [Group W]
  {π : P.normalizerInZero →* W} {Sgen : Set W}

namespace IsBuildingTitsSystem

variable (hD : P.toValuationBuildingData.SatisfiesApartmentAxioms)
  (hT : P.IsBuildingTitsSystem Ca π Sgen)
include hD hT

/-- The chambers of the reduced building are exactly the facets whose stabilizer in `G(F)^0` is
a conjugate of the Iwahori subgroup. -/
theorem isChamber_iff_facetZeroStabilizer (C : BuildingFacet P.toValuationBuildingData) :
    P.IsChamber C.val ↔
      ∃ g : P.zeroSubgroup,
        P.facetZeroStabilizer C = conjugateSubgroup g (P.chamberZeroStabilizerIn Ca) := by
  constructor
  · intro hC
    obtain ⟨g, hg⟩ := hT.isParabolic_facetZeroStabilizer C
    obtain ⟨Fd, hFd⟩ := hT.exists_facetZeroStabilizer_eq
      (hT.isTitsSystem.isAdmissibleParabolic_conjugate_borel g)
    have hle : P.facetZeroStabilizer Fd ≤ P.facetZeroStabilizer C := by
      rw [hFd]
      exact hg
    have hCF := (hT.facetPrecedes_iff C Fd).2 hle
    have hCd : C = Fd := P.toValuationBuildingData.eq_of_isChamber_of_facetPrecedes hD hC hCF
    subst hCd
    exact ⟨g, hFd⟩
  · rintro ⟨g, hg⟩
    obtain ⟨Cc, hCc, hCCc⟩ := P.toValuationBuildingData.exists_isChamber_facetPrecedes hD C
    have hle : P.facetZeroStabilizer Cc ≤ conjugateSubgroup g (P.chamberZeroStabilizerIn Ca) := by
      rw [← hg]
      exact (hT.facetPrecedes_iff C Cc).1 hCCc
    have heq := hT.isTitsSystem.eq_conjugate_borel_of_isAdmissible_of_le
      (hT.bijOn_facetZeroStabilizer.mapsTo (Set.mem_univ Cc)) g hle
    have hCcC : Cc = C :=
      hT.bijOn_facetZeroStabilizer.injOn (Set.mem_univ _) (Set.mem_univ _) (heq.trans hg.symm)
    rw [← hCcC]
    exact hCc

/-- The stabilizers of the chambers above a facet `F` are exactly the conjugates of the Iwahori
subgroup contained in the stabilizer of `F`. -/
theorem image_facetZeroStabilizer_chambers (Fy : BuildingFacet P.toValuationBuildingData) :
    P.facetZeroStabilizer ''
        {C : BuildingFacet P.toValuationBuildingData |
          P.IsChamber C.val ∧ FacetPrecedes P.toValuationBuildingData Fy C} =
      borelsBelow (P.chamberZeroStabilizerIn Ca) (P.facetZeroStabilizer Fy) := by
  ext H
  constructor
  · rintro ⟨C, ⟨hC, hFC⟩, rfl⟩
    obtain ⟨g, hg⟩ := (hT.isChamber_iff_facetZeroStabilizer hD C).1 hC
    exact ⟨⟨g, hg⟩, (hT.facetPrecedes_iff Fy C).1 hFC⟩
  · rintro ⟨⟨g, rfl⟩, hle⟩
    obtain ⟨C, hC⟩ := hT.exists_facetZeroStabilizer_eq
      (hT.isTitsSystem.isAdmissibleParabolic_conjugate_borel g)
    refine ⟨C, ⟨(hT.isChamber_iff_facetZeroStabilizer hD C).2 ⟨g, hC⟩, ?_⟩, hC⟩
    apply (hT.facetPrecedes_iff Fy C).2
    rw [hC]
    exact hle

/-- **Chambers above a facet.** The number of chambers above a facet `F` is the number of
conjugates of the Iwahori subgroup contained in the stabilizer of `F`. -/
theorem ncard_chambers_facetPrecedes (Fy : BuildingFacet P.toValuationBuildingData) :
    {C : BuildingFacet P.toValuationBuildingData |
        P.IsChamber C.val ∧ FacetPrecedes P.toValuationBuildingData Fy C}.ncard =
      (borelsBelow (P.chamberZeroStabilizerIn Ca) (P.facetZeroStabilizer Fy)).ncard := by
  rw [← hT.image_facetZeroStabilizer_chambers hD Fy,
    (hT.bijOn_facetZeroStabilizer.injOn.mono (Set.subset_univ _)).ncard_image]

/-- **Chambers through a point.** The number of chambers whose closure contains a point `y` is
the number of conjugates of the Iwahori subgroup contained in the stabilizer of the facet of
`y`. -/
theorem ncard_chambers_mem_closure (y : P.ReducedBuilding) :
    {C : BuildingFacet P.toValuationBuildingData |
        P.IsChamber C.val ∧ y ∈ P.buildingFacetClosure C}.ncard =
      (borelsBelow (P.chamberZeroStabilizerIn Ca)
        (P.facetZeroStabilizer (P.buildingFacetAt y))).ncard := by
  rw [← hT.ncard_chambers_facetPrecedes hD]
  congr 1
  ext C
  simp only [Set.mem_ofPred_eq,
    P.toValuationBuildingData.mem_buildingFacetClosure_iff_facetPrecedes hD C y]

/-- If the stabilizer of the facet of `y` contains the Iwahori subgroup, the number of chambers
whose closure contains `y` is the index of the Iwahori subgroup in that stabilizer. -/
theorem ncard_chambers_mem_closure_eq_relIndex (y : P.ReducedBuilding)
    (hI : P.chamberZeroStabilizerIn Ca ≤ P.facetZeroStabilizer (P.buildingFacetAt y)) :
    {C : BuildingFacet P.toValuationBuildingData |
        P.IsChamber C.val ∧ y ∈ P.buildingFacetClosure C}.ncard =
      (P.chamberZeroStabilizerIn Ca).relIndex (P.facetZeroStabilizer (P.buildingFacetAt y)) := by
  rw [hT.ncard_chambers_mem_closure hD y, hT.isTitsSystem.ncard_borelsBelow hI]

end IsBuildingTitsSystem

end Langlands.Geometry.Building.ParahoricBuildingData
