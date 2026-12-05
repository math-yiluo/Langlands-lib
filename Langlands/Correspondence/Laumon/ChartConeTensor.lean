import Langlands.CategoryTheory.DerivedUnitConeTensor
import Langlands.CategoryTheory.DerivedTensoratorOnComplexes
import Langlands.CategoryTheory.DerivedFactorRealization
import Langlands.Correspondence.Laumon.ChartSpecializationCone
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.Monoidal

/-!
# Twists of the cone triangles of specialization on a strict chart

The cone triangles of specialization on a strict chart (`chartConeTriangle`) are the derived cone
triangles of the whiskered unit `i^* ⟶ i^* j_* j^*` of the pullback and pushforward along the
geometric generic fibre `j`. The generic comparison `DerivedTensorCone.unitConeTensorHom` gives
a morphism of triangles `T(K) ⊗ Li^* W ⟶ T(K ⊗ W)`, natural in `K` and `W`
(`chartConeTensorHom`). Under the identifications of the first two vertices with `Li^*` and with
nearby cycles `Li^* Rj_* Lj^*` (`chartConeTriangleπ₁Iso`, `chartConeTriangleπ₂Iso`), its first
component is the tensorator of `Li^*` (`chartConeTensorHom_hom₁`) and its second component is the
tensorator of `Li^*` followed by `Li^*` of the projection morphism of `Lj^* ⊣ Rj_*` and of `Rj_*`
of the tensorator of `Lj^*` (`chartConeTensorHom_hom₂`). The compatibility of the derived
tensorators of `Li^*` and `Lj^*` with the tensorators on complexes is
`DerivedTensorCone.objQIso_tensor_of_laxSquare` applied to the lax square
`leftDerivedUpperStarTensor_laxSquare` of weil-conjectures.

## Instances

The generic results are stated for the monoidal structure `DerivedCategory.instMonoidalCategory`
of the derived category of a Grothendieck abelian monoidal category
(`derivedTensorMonoidal`). The monoidal structure of the derived pullback,
`monoidal_leftDerivedUpperStar`, is stated in weil-conjectures for the monoidal structure
`Mod.derivedMonoidalCategory`; the two monoidal structures agree by unfolding, but not at the
transparency of instance search. `derivedTensorMonoidalUpperStar` restates the monoidal structure
of the derived pullback for `derivedTensorMonoidal`; it is a local instance of this module. The
module also removes the instance `ModuleRingedComparison.internalPullMonoidal` of the
underived pullback, so that instance search finds the monoidal structure `monoidal_upperStar` that
`leftDerivedUpperStarTensor_laxSquare` uses.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory
open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open Langlands.DerivedCone Langlands.DerivedTensorCone

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal

/-- The monoidal structure on the derived category of `Λ`-modules on `T` given by the derived
tensor product of a Grothendieck abelian monoidal category (`DerivedCategory.instMonoidalCategory`).
-/
abbrev derivedTensorMonoidal (T : Scheme.{u}) : MonoidalCategory (DerivedCategory (CategoryTheory.Mod
    (Sheaf (Scheme.ProEt.topology T) Ab.{u + 1}) (condensedRingObj Λ T))) :=
  DerivedCategory.instMonoidalCategory _

/-- The monoidal structure `monoidal_leftDerivedUpperStar` of the derived pullback along `f`, for
the monoidal structures `derivedTensorMonoidal` of the derived categories. -/
@[reducible] def derivedTensorMonoidalUpperStar {X Y : Scheme.{u}} (f : X ⟶ Y) :
    @Functor.Monoidal _ _ (derivedTensorMonoidal Λ Y) _ _ (derivedTensorMonoidal Λ X)
      L((f)^*⟦Λ⟧) :=
  monoidal_leftDerivedUpperStar Λ f

attribute [local instance 50000] derivedTensorMonoidalUpperStar

variable {k : Type u} [Field k] {A : Type u} [CommRing A] {ι : A →+* endStrictRing k}
  {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The tensor comparison `T(K) ⊗ Li^* W ⟶ T(K ⊗ W)` of the cone triangles of specialization on a
strict chart, natural in `K` and `W`: `DerivedTensorCone.unitConeTensorHom` for the whiskered unit
of `j^* ⊣ j_*` and `i^*`. -/
def chartConeTensorHom :
    sourceBifunctor (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
        (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧) ⟶
      targetBifunctor (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
        (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)) :=
  unitConeTensorHom (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)

/-- The first component of `chartConeTensorHom` is the tensorator of `Li^*`. -/
theorem chartConeTensorHom_hom₁
    (K W : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    (((chartConeTensorHom Λ f).app K).app W).hom₁ ≫ (chartConeTriangleπ₁Iso Λ f).hom.app (K ⊗ W) =
      (chartConeTriangleπ₁Iso Λ f).hom.app K ▷ L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj W ≫
        Functor.LaxMonoidal.μ L(((traitNearbyModel ι f).i)^*⟦Λ⟧) K W :=
  unitConeTensorHom_hom₁ _ _
    (objQIso_tensor_of_laxSquare ((traitNearbyModel ι f).i)^*⟦Λ⟧
      (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (leftDerivedUpperStarTensor_laxSquare Λ _)) K W

/-- The second component of `chartConeTensorHom`: the tensorator of `Li^*`, followed by `Li^*` of
the projection morphism `Rj_* Lj^* K ⊗ W ⟶ Rj_* (Lj^* K ⊗ Lj^* W)` of the derived adjunction
`Lj^* ⊣ Rj_*` and of `Rj_*` of the tensorator of `Lj^*`. -/
theorem chartConeTensorHom_hom₂ (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    (K W : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    (((chartConeTensorHom Λ f).app K).app W).hom₂ ≫
        (chartConeTriangleπ₂Iso Λ f h).hom.app (K ⊗ W) =
      (chartConeTriangleπ₂Iso Λ f h).hom.app K ▷ L(((traitNearbyModel ι f).i)^*⟦Λ⟧).obj W ≫
        Functor.LaxMonoidal.μ L(((traitNearbyModel ι f).i)^*⟦Λ⟧)
          (R(((traitNearbyModel ι f).j)_*⟦Λ⟧).obj (L(((traitNearbyModel ι f).j)^*⟦Λ⟧).obj K)) W ≫
        L(((traitNearbyModel ι f).i)^*⟦Λ⟧).map
          ((Adjunction.derivedAdjunction
              (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)).projectionMorphism
              (L(((traitNearbyModel ι f).j)^*⟦Λ⟧).obj K) W ≫
            R(((traitNearbyModel ι f).j)_*⟦Λ⟧).map
              (Functor.LaxMonoidal.μ L(((traitNearbyModel ι f).j)^*⟦Λ⟧) K W)) := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  have := preservesKInjectiveComplexes_upperStar Λ (traitNearbyModel ι f).j
  exact unitConeTensorHom_hom₂ _ _
    (asIso (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (Adjunction.derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
    (objQIso_tensor_of_laxSquare ((traitNearbyModel ι f).i)^*⟦Λ⟧
      (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (leftDerivedUpperStarTensor_laxSquare Λ _))
    (objQIso_tensor_of_laxSquare ((traitNearbyModel ι f).j)^*⟦Λ⟧
      (asIso (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit)
      (leftDerivedUpperStarTensor_laxSquare Λ _))
    (counitCompat_derivedAdjunction (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))
    K W

end Langlands.Henniart.Laumon
