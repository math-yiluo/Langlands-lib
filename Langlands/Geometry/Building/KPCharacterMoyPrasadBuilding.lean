import Langlands.Geometry.Building.KPCharacterMoyPrasad
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.BruhatTitsCompletionCertificateStatement

/-! # Geometric-character groups at all points of the unramified building -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000

namespace Langlands.Geometry.Building

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

/-- Extend the apartment subgroup to the reduced building by conjugation. -/
def reducedMoyPrasad (y : B.ReducedBuilding) (r : ℝ≥0) : Subgroup (rationalPoints H) :=
  let p := B.exists_smul_apartmentMap y
  (B.moyPrasad hT p.choose_spec.choose r).map (MulAut.conj p.choose).toMonoidHom

/-- The value is independent of the presentation by a translated apartment. -/
theorem reducedMoyPrasad_smul_apartmentMap (g : rationalPoints H) (x : B.Apartment) (r : ℝ≥0) :
    B.reducedMoyPrasad hT (g • B.apartmentMap x) r =
      (B.moyPrasad hT x r).map (MulAut.conj g).toMonoidHom := by
  let p := B.exists_smul_apartmentMap (g • B.apartmentMap x)
  have hx : B.apartmentMap p.choose_spec.choose =
      (p.choose⁻¹ * g) • B.apartmentMap x := by
    rw [mul_smul, eq_inv_smul_iff]
    exact p.choose_spec.choose_spec
  have he := (localMoyPrasadGroupProperties F H B hT).2.1.1 _ _ _ hx r
  change (B.moyPrasad hT p.choose_spec.choose r).map (MulAut.conj p.choose).toMonoidHom = _
  rw [← he, Subgroup.map_map]
  congr 1
  ext z
  simp [mul_assoc]

theorem reducedMoyPrasad_apartmentMap (x : B.Apartment) (r : ℝ≥0) :
    B.reducedMoyPrasad hT (B.apartmentMap x) r = B.moyPrasad hT x r := by
  have he : (MulAut.conj (1 : rationalPoints H)).toMonoidHom = MonoidHom.id _ := by
    ext
    simp
  simpa only [one_smul, he, Subgroup.map_id] using B.reducedMoyPrasad_smul_apartmentMap hT 1 x r

theorem reducedMoyPrasad_smul (g : rationalPoints H) (y : B.ReducedBuilding) (r : ℝ≥0) :
    B.reducedMoyPrasad hT (g • y) r =
      (B.reducedMoyPrasad hT y r).map (MulAut.conj g).toMonoidHom := by
  obtain ⟨k, x, rfl⟩ := B.exists_smul_apartmentMap y
  rw [← mul_smul, reducedMoyPrasad_smul_apartmentMap, reducedMoyPrasad_smul_apartmentMap,
    Subgroup.map_map]
  congr 1
  ext z
  simp [mul_assoc]

theorem reducedMoyPrasad_antitone (y : B.ReducedBuilding) :
    Antitone (B.reducedMoyPrasad hT y) := by
  obtain ⟨g, x, rfl⟩ := B.exists_smul_apartmentMap y
  intro r s hrs
  rw [reducedMoyPrasad_smul_apartmentMap, reducedMoyPrasad_smul_apartmentMap]
  exact Subgroup.map_mono (B.moyPrasad_antitone hT x hrs)

end MaximalUnramified.BuildingData

open private unramifiedComparisonFieldsAffineHom from
  Langlands.Geometry.Building.KPUnramifiedComparisonFieldStatements
attribute [local instance] unramifiedComparisonFieldsAffineHom

/-- A valid KP assignment with unramified descent supports the weak and strict
character groups by pullback along every compatible building embedding. -/
def ConstructedCharacterMoyPrasadStatement : Prop :=
  ∃ (A : KPBuildingAssignment.{u}) (hA : A.IsValid),
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      (hG : IsConnectedReductive G),
      let D := A.datum F G hG
      let P := D.base
      let hP := (hA F G hG).affineRootSystem.apartmentAxioms
      D.SatisfiesUnramifiedDescent ∧
      Nonempty (Σ t : P.UnramifiedComparisonTorus, t.ApartmentLift) ∧
      ∀ (t : P.UnramifiedComparisonTorus) (L : t.ApartmentLift) (y : P.ReducedBuilding) (r : ℝ≥0),
        let U := L.buildingData.reducedMoyPrasad L.centralizer_isTorus (L.buildingMap y)
        let i := rationalExtend F (UnramifiedClosure F) G
        (U r).comap i = P.characterMoyPrasad hP y r ∧
        (⨆ (s : ℝ≥0) (_ : r < s), U s).comap i = P.characterMoyPrasadPlus hP y r

end Langlands.Geometry.Building
