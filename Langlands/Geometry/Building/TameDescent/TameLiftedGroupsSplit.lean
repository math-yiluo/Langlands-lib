import Langlands.Geometry.Building.TameDescent.TameLiftedGroups
import Langlands.GroupScheme.Torus.FiniteGaloisSplitMaximal

/-! # Lifted group comparison for a tame splitting extension -/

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

/-- The translated group comparison in two unramified apartment lifts at
positive depth, assuming a split maximal torus over the upper local field. -/
def TameLiftedGroupsSplitStatement : Prop :=
  ∀ (𝔅 : KPBuildingAssignment.{u}), 𝔅.IsValid → 𝔅.SatisfiesUnramifiedDescent →
    ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F]
      (l : Type u) [Field l] [ValuativeRel l] [TopologicalSpace l]
      [IsNonarchimedeanLocalField l] [Algebra F l] [FiniteDimensional F l] [IsGalois F l],
      IsValuationExtension F l →
      ∀ e : ℕ, IsRamificationIndex F l e → ¬ ringChar 𝓀[F] ∣ e →
      let K : Type u := inertiaFixedField F
      let L : Type u := inertiaFixedField l
      ∀ [Algebra F L] [IsScalarTower F l L] [Algebra K L] [IsScalarTower F K L]
        [FiniteDimensional K L] [IsGalois K L] [IsCyclic (L ≃ₐ[K] L)],
        Module.finrank K L = e →
        (∀ a : Kˣ, IntegerValuation.order (MaximalUnramified.valuation l)
            (Units.map (algebraMap K L).toMonoidHom a) =
          (e : ℝ) * IntegerValuation.order (MaximalUnramified.valuation F) a) →
      ∀ (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
        (hG : IsConnectedReductive G)
        (_hsplit : HasSplitMaximalTorus (baseChanged F l G))
        (ρ : (l ≃ₐ[F] l) →* Equiv.Perm (𝔅.baseChangeBuilding F l G hG)),
        𝔅.IsGaloisBuildingAction F l G hG ρ →
      ∀ emb : 𝔅.building F G hG → 𝔅.baseChangeBuilding F l G hG,
        𝔅.IsTameDescentEmbedding F l G hG e ρ emb →
      let P := (𝔅.datum F G hG).base
      let Q := (𝔅.datum l (baseChanged F l G) (isConnectedReductive_baseChanged F l G hG)).base
      ∀ (t : P.UnramifiedComparisonTorus) (A : t.ApartmentLift)
        (t' : Q.UnramifiedComparisonTorus) (B : t'.ApartmentLift)
        (g : rationalPoints G) (x : P.Apartment) (h : rationalPoints (baseChanged F l G))
        (z : Q.Apartment), emb (g • P.apartmentMap x) = h • Q.apartmentMap z →
      ∀ r : ℝ≥0, 0 < r →
        let M := (A.buildingData.minimalCongruentMoyPrasad A.centralizer_isTorus (A.e x) r).map
          (rationalPoints.map ((baseChanged F K G).innerIso (rationalExtend F K G g)).hom)
        let N := (B.buildingData.minimalCongruentMoyPrasad B.centralizer_isTorus (B.e z) (e * r)).map
          (rationalPoints.map (liftedTameIso F l K L G h).hom)
        N.comap (rationalExtend K L (baseChanged F K G)) = M ∧
          ∀ σ : L ≃ₐ[K] L,
            N.map (rationalConjugate K L (baseChanged F K G) σ).toMonoidHom = N

end Langlands.Geometry.Building
