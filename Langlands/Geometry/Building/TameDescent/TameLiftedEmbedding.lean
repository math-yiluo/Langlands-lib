import Langlands.Geometry.Building.TameDescent.TameLiftedGroups
import Langlands.Geometry.Building.KPUnramifiedLiftParahoricDescent
import Langlands.Geometry.Building.ValuationBuildingChartIso

/-! # Compatibility of a fixed-point embedding with unramified lifts -/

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

/-- An embedding onto the Galois fixed locus between the upper buildings agrees
on the unramified lifts with the given local tame descent embedding. -/
def TameLiftedEmbeddingStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      ∀ e : ℕ,
      let K : Type u := inertiaFixedField F
      let L : Type u := inertiaFixedField l
      ∀ [Algebra F L] [IsScalarTower F l L] [Algebra K L] [IsScalarTower F K L],
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
        𝔅.IsTameDescentEmbedding F l G hG e ρ emb →
      let P := (𝔅.datum F G hG).base
      let Q := (𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).base
      ∀ (t : P.UnramifiedComparisonTorus) (A : t.ApartmentLift)
        (t' : Q.UnramifiedComparisonTorus) (B : t'.ApartmentLift),
      let f := towerBaseChangeIso F l L G ≪≫ (towerBaseChangeIso F K L G).symm
      (∀ (σ : L ≃ₐ[K] L) (x : Lˣ), IntegerValuation.order (MaximalUnramified.valuation l)
          (Units.map σ.toMonoidHom x) = IntegerValuation.order (MaximalUnramified.valuation l) x) ∧
      ∃ τ : (L ≃ₐ[K] L) →* Equiv.Perm B.buildingData.ReducedBuilding,
        (∀ σ : L ≃ₐ[K] L, ∃ (t : rationalPoints (baseChanged l L (baseChanged F l G)))
          (a : B.buildingData.Apartment ≃ᵃ[ℝ] B.buildingData.Apartment),
          B.buildingData.apartment.IsChartIso B.buildingData.apartment
            ((rationalPoints.map f.inv).comp
              ((rationalConjugate K L (baseChanged F K G) σ).toMonoidHom.comp
                (rationalPoints.map f.hom))) t a (τ σ)) ∧
        ∀ I : A.buildingData.ReducedBuilding → B.buildingData.ReducedBuilding,
          Function.Injective I →
          (∀ (g : rationalPoints (baseChanged F K G)) y, I (g • y) =
            rationalPoints.map f.inv (rationalExtend K L (baseChanged F K G) g) • I y) →
          Set.range I = {y | ∀ σ, τ σ y = y} →
          (∀ g : rationalPoints (baseChanged F K G),
            ∃ (h : rationalPoints (baseChanged l L (baseChanged F l G)))
              (a : A.buildingData.Apartment →ᵃ[ℝ] B.buildingData.Apartment),
              ∀ x, I (g • A.buildingData.apartmentMap x) = h • B.buildingData.apartmentMap (a x)) →
          ∀ y, I (A.buildingMap y) = B.buildingMap (emb y)

end Langlands.Geometry.Building
