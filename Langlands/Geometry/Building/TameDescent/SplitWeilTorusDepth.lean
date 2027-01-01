import Langlands.Geometry.Building.TameDescent.BuildingDescent
import Langlands.Geometry.Building.TameDescent.WeilTorusFiltration

/-! # Scaled torus depth for the Weil restriction of a split torus -/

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

/-- Comparison on all points of the Weil restriction over the maximal unramified
fields in a tame tower for a split upper torus, with separately normalized orders. -/
def SplitWeilTorusDepthStatement : Prop :=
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
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of L))) [IsAffine T.X.left]
        [IsAffineHom T.X.hom] [LocallyOfFiniteType T.X.hom] (hT : IsTorus T.toGrp)
        (_hSplit : IsSplitTorus T.toGrp)
        (U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine U.X.left]
        (hU : IsTorus U.toGrp) (j : U.toGrp ≅ weilRestriction K L T.toGrp)
        (r : ℝ≥0), 0 < r →
      ((minimalCongruentPoints F U hU r).map (rationalPoints.map j.hom)).map
          (weilRationalPointsEquiv K L T.toGrp).toMonoidHom =
        minimalCongruentPoints l T hT (e * r)

end Langlands.Geometry.Building
