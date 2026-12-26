import Langlands.Geometry.Building.KPCharacterMoyPrasadBuilding
import Langlands.Geometry.Building.KPCharacterMoyPrasadDescentProof
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateProof

/-! # Character filtration on the constructed Bruhat–Tits building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

open private unramifiedComparisonFieldsAffineHom from
  Langlands.Geometry.Building.KPUnramifiedComparisonFieldStatements
attribute [local instance] unramifiedComparisonFieldsAffineHom

namespace ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

variable {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift)

local notation "ιK" => rationalExtend F (UnramifiedClosure F) G

/-- Pullback at every point of the reduced building, along the embedding of the lift. -/
theorem comap_reducedMoyPrasad_eq (hP : P.SatisfiesApartmentAxioms)
    (y : P.ReducedBuilding) (r : ℝ≥0) :
    (L.buildingData.reducedMoyPrasad L.centralizer_isTorus (L.buildingMap y) r).comap ιK =
      P.characterMoyPrasad hP y r := by
  obtain ⟨g, x, rfl⟩ := P.exists_smul_apartmentMap y
  rw [L.buildingMap_smul, L.buildingMap_apartmentMap,
    L.buildingData.reducedMoyPrasad_smul_apartmentMap, P.characterMoyPrasad_smul,
    P.characterMoyPrasad_apartmentMap, ← L.comap_characterMoyPrasad_eq hP x r,
    Subgroup.map_equiv_eq_comap_symm', Subgroup.map_equiv_eq_comap_symm']
  ext z
  simp only [Subgroup.mem_comap, MulEquiv.coe_toMonoidHom, MulAut.conj_symm_apply, map_mul, map_inv]

/-- Pullback of the strict unramified filtration at the image of any point. -/
theorem comap_reducedMoyPrasadPlus_eq (hP : P.SatisfiesApartmentAxioms)
    (y : P.ReducedBuilding) (r : ℝ≥0) :
    (⨆ (s : ℝ≥0) (_ : r < s),
      L.buildingData.reducedMoyPrasad L.centralizer_isTorus (L.buildingMap y) s).comap ιK =
      P.characterMoyPrasadPlus hP y r := by
  ext z
  rw [Subgroup.mem_comap, mem_iSup_depth_gt
    (L.buildingData.reducedMoyPrasad_antitone L.centralizer_isTorus (L.buildingMap y)),
    P.mem_characterMoyPrasadPlus]
  simp only [← L.comap_reducedMoyPrasad_eq hP, Subgroup.mem_comap]

end ParahoricBuildingData.UnramifiedComparisonTorus.ApartmentLift

/-- A single valid KP assignment realizes geometric-character descent over every
nonarchimedean local field for every connected reductive group. -/
theorem constructedCharacterMoyPrasad : ConstructedCharacterMoyPrasadStatement.{u} := by
  obtain ⟨A, hA, hD⟩ := bruhatTitsCompletionCertificate.{u}
  refine ⟨A, hA, ?_⟩
  intro F _ _ _ _ G _ hG
  let P := (A.datum F G hG).base
  have hP : P.SatisfiesApartmentAxioms := (hA F G hG).affineRootSystem.apartmentAxioms
  refine ⟨hD F G hG, ⟨P.unramifiedApartmentLift⟩, ?_⟩
  intro t L y r
  exact ⟨L.comap_reducedMoyPrasad_eq hP y r, L.comap_reducedMoyPrasadPlus_eq hP y r⟩

end Langlands.Geometry.Building
