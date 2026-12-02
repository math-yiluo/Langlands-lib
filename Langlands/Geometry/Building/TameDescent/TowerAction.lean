import Langlands.Geometry.Building.TameDescent.BuildingIsoComparison
import Langlands.Geometry.Building.TameDescent.GaloisAction
import Langlands.GroupScheme.GaloisPointTowerBaseChange
import Langlands.GroupScheme.GaloisCocycleFiniteRecovery

/-! # The relative Galois action in a tower of building base changes -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme.GaloisPointComparison

variable (F U L : Type u) [Field F] [Field U] [Field L]
  [Algebra F U] [Algebra F L] [Algebra U L] [IsScalarTower F U L]
  (G : GroupScheme (Spec (CommRingCat.of F)))

/-- The point map of the tower isomorphism carries extension from `G_U` to relative
extension on the direct base changes. -/
theorem towerBaseChangeIso_map_rationalExtend (g : rationalPoints (baseChanged F U G)) :
    rationalPoints.map (towerBaseChangeIso F U L G).hom
        (rationalExtend U L (baseChanged F U G) g) = relativeRationalExtend F U L G g := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [baseChangeCoeffEquiv_towerBaseChangeIso, baseChangeCoeffEquiv_rationalExtend,
    coefficientBaseChangeEquiv_extend, coefficientBaseChangeEquiv_rationalCoeffEquiv,
    baseChangeCoeffEquiv_relativeRationalExtend]

/-- The point map of the tower isomorphism identifies conjugation over `U` with
conjugation by the same automorphism regarded as an `F`-automorphism. -/
theorem towerBaseChangeIso_map_rationalConjugate (σ : L ≃ₐ[U] L)
    (g : rationalPoints (baseChanged U L (baseChanged F U G))) :
    rationalPoints.map (towerBaseChangeIso F U L G).hom
        (rationalConjugate U L (baseChanged F U G) σ g) =
      rationalConjugate F L G (σ.restrictScalars F)
        (rationalPoints.map (towerBaseChangeIso F U L G).hom g) := by
  apply (baseChangeCoeffEquiv F L G).injective
  rw [baseChangeCoeffEquiv_rationalConjugate, baseChangeCoeffEquiv_towerBaseChangeIso,
    baseChangeCoeffEquiv_towerBaseChangeIso, baseChangeCoeffEquiv_rationalConjugate,
    coefficientBaseChangeEquiv_conjugate]
  rfl

end Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.Geometry.Building.KPBuildingAssignment

variable (𝔅 : KPBuildingAssignment.{u})
  (F : Type u) [Field F]
  (U : Type u) [Field U]
  (L : Type u) [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  [Algebra F U] [Algebra F L] [Algebra U L] [IsScalarTower F U L]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
  (hG : IsConnectedReductive G)

local notation "Gᵤ" => baseChanged F U G
local notation "hGᵤ" => isConnectedReductive_baseChanged F U G hG

/-- The identification of the buildings of the iterated and direct upper base changes,
with the torus and affine chart of the comparison. -/
def towerBuildingComparison :
    (𝔅.baseChangeBuildingData U L Gᵤ hGᵤ).IsoComparison
      (𝔅.baseChangeBuildingData F L G hG) (towerBaseChangeIso F U L G) :=
  (𝔅.baseChangeBuildingData U L Gᵤ hGᵤ).isoComparison _ (towerBaseChangeIso F U L G)

variable (ρ : (L ≃ₐ[F] L) →* Equiv.Perm (𝔅.baseChangeBuilding F L G hG))

/-- Restrict the given Galois action to the relative automorphisms and transport it
through the building comparison for the tower. -/
def relativeGaloisBuildingAction : (L ≃ₐ[U] L) →*
    Equiv.Perm (𝔅.baseChangeBuilding U L Gᵤ hGᵤ) :=
  ((𝔅.towerBuildingComparison F U L G hG).equiv.symm.permCongrHom.toMonoidHom).comp
    (ρ.comp (AlgEquiv.restrictScalarsHom F))

/-- The tower comparison intertwines the transported action and the restriction. -/
theorem towerBuildingComparison_relativeGaloisBuildingAction (σ : L ≃ₐ[U] L)
    (y : 𝔅.baseChangeBuilding U L Gᵤ hGᵤ) :
    (𝔅.towerBuildingComparison F U L G hG).equiv
        (𝔅.relativeGaloisBuildingAction F U L G hG ρ σ y) =
      ρ (σ.restrictScalars F) ((𝔅.towerBuildingComparison F U L G hG).equiv y) :=
  Equiv.apply_symm_apply _ _

/-- The transported restriction is a Galois building action for the upper extension
of the tower. -/
theorem isGaloisBuildingAction_relativeGaloisBuildingAction
    [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [ValuativeRel U] [TopologicalSpace U] [IsNonarchimedeanLocalField U]
    (hρ : 𝔅.IsGaloisBuildingAction F L G hG ρ) :
    𝔅.IsGaloisBuildingAction U L Gᵤ hGᵤ
      (𝔅.relativeGaloisBuildingAction F U L G hG ρ) := by
  let c := 𝔅.towerBuildingComparison F U L G hG
  intro σ
  refine ⟨(c.isEquivariantBuildingIso.1.trans (hρ (σ.restrictScalars F)).1).trans
    c.isBuildingIso_symm, ?_⟩
  intro g y
  apply c.equiv.injective
  change c.equiv (𝔅.relativeGaloisBuildingAction F U L G hG ρ σ (g • y)) =
    c.equiv (rationalConjugate U L Gᵤ σ g •
      (𝔅.relativeGaloisBuildingAction F U L G hG ρ σ y))
  rw [c.isEquivariantBuildingIso.2, towerBaseChangeIso_map_rationalConjugate]
  simp only [c, towerBuildingComparison_relativeGaloisBuildingAction]
  rw [(𝔅.towerBuildingComparison F U L G hG).isEquivariantBuildingIso.2,
    (hρ (σ.restrictScalars F)).2]

end Langlands.Geometry.Building.KPBuildingAssignment
