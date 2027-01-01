import Langlands.Geometry.Building.TameDescent.TameLiftedGroups

/-! # Galois stability at a lifted fixed point -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 100000

/-- At a fixed local building point, the translated group of an unramified
apartment lift is stable under the upper Galois action at every depth. -/
def LiftedGroupStabilityStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      let K : Type u := inertiaFixedField F
      let L : Type u := inertiaFixedField l
      ∀ [Algebra F L] [IsScalarTower F l L] [Algebra K L] [IsScalarTower F K L],
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      let Q := (𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).base
      ∀ (t : Q.UnramifiedComparisonTorus) (B : t.ApartmentLift)
        (h : rationalPoints (baseChanged F l G)) (z : Q.Apartment),
        (∀ τ, ρ τ (h • Q.apartmentMap z) = h • Q.apartmentMap z) →
      ∀ r : ℝ≥0,
        let N := (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e z) r).map
          (rationalPoints.map (liftedTameIso F l K L G h).hom)
        ∀ σ : L ≃ₐ[K] L,
          N.map (rationalConjugate K L (baseChanged F K G) σ).toMonoidHom = N

end Langlands.Geometry.Building
