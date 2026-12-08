import Langlands.Geometry.Building.KPMoyPrasadCongruenceHom
import Langlands.Geometry.Building.TameDescent.IntegerFieldBuildingComparison
import Langlands.GroupScheme.IntegralModel.LieLatticeCoefficientExtension
import Langlands.LocalField.AlgebraicExtensionValuation

/-! # The upper Moy–Prasad comparison under coefficient isomorphisms -/

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalField Langlands.LocalGalois.Separable
open scoped CategoryTheory.MonObj NNReal

universe u

namespace Langlands.Geometry.Building

/-- In a valuation-preserving square of coefficient isomorphisms, the upper chart
comparison identifies the minimal congruent depth groups and reflects membership
in the Lie lattices of the smooth depth models. -/
def UpperMoyPrasadFieldIsoStatement : Prop :=
  ∀ (F l : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
    [IsNonarchimedeanLocalField l] [Algebra (inertiaFixedField l) (inertiaFixedField F)]
    (G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField l)))) [IsAffineHom G.X.hom]
    (H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))) [IsAffineHom H.X.hom]
    (B : MaximalUnramified.BuildingData l G) (C : MaximalUnramified.BuildingData F H)
    (hT : IsTorus B.centralizer.Z) (hU : IsTorus C.centralizer.Z)
    (g : baseChanged (inertiaFixedField l) (inertiaFixedField F) G ≅ H)
    (_ : Function.Bijective (algebraMap (inertiaFixedField l) (inertiaFixedField F)))
    (_ : ∀ t : (inertiaFixedField l)ˣ, IntegerValuation.order
      (MaximalUnramified.valuation F)
      (Units.map (algebraMap (inertiaFixedField l) (inertiaFixedField F)).toMonoidHom t) =
        IntegerValuation.order (MaximalUnramified.valuation l) t)
    (f : SeparableClosure l ≃+* SeparableClosure F)
    (_ : (algebraMap (inertiaFixedField F) (SeparableClosure F)).comp
        (algebraMap (inertiaFixedField l) (inertiaFixedField F)) =
      f.toRingHom.comp (algebraMap (inertiaFixedField l) (SeparableClosure l)))
    (_ : ∀ z, algebraicExtensionAddValuation F (SeparableClosure F) (f z) =
      algebraicExtensionAddValuation l (SeparableClosure l) z),
    let b := baseMap (inertiaFixedField l) (inertiaFixedField F)
    let θ := (rationalPoints.map g.hom).comp
      (rationalExtend (inertiaFixedField l) (inertiaFixedField F) G)
    ∃ (c : rationalPoints H) (s : (CommGroupScheme.baseChange b).obj B.S ≅ C.S)
      (a : B.Apartment ≃ᵃ[ℝ] C.Apartment) (E : B.ReducedBuilding ≃ C.ReducedBuilding),
      (GroupScheme.baseChange b).map B.i ≫ g.hom =
          CommGroupScheme.groupHom s.hom ≫ C.i ≫ (H.innerIso c).hom ∧
      B.apartment.IsChartIso C.apartment θ c a E ∧
      ∀ (x : B.Apartment) (y : C.Apartment), E (B.apartmentMap x) = C.apartmentMap y →
        ∀ r : ℝ≥0,
          (B.minimalCongruentMoyPrasad hT x r).map θ = C.minimalCongruentMoyPrasad hU y r ∧
          ∀ X : GenericLie (fixedFieldIntegers l) G,
            GenericLie.map (fixedFieldIntegers F) g.hom
              (GenericLie.baseChangeMap (fixedFieldIntegers l) (fixedFieldIntegers F)
                (inertiaFixedField F) G X) ∈ C.moyPrasadDepthLie hU y r ↔
              X ∈ B.moyPrasadDepthLie hT x r

end Langlands.Geometry.Building
