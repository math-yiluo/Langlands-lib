import Langlands.Correspondence.Laumon.VanishingCyclesFunctorialConeStatement
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleStatement
import Langlands.CategoryTheory.DerivedUnitCone
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.WeaklyEtale

/-!
# The functorial cone of specialization on a strict chart

Specialization `Li^* ⟶ Ψ` on a strict chart (`chartSpecializationNatTrans`) is `Li^*` of the unit
of the derived adjunction `Lj^* ⊣ Rj_*` for the projection `j` from the geometric generic fibre. If
`j` is weakly étale (hypothesis `StrictTraitGenericPointsWeaklyEtaleStatement`), the pullback
`j^*` preserves K-injective complexes, and
`Langlands.CategoryTheory.DerivedUnitCone` gives a functorial cone of specialization
(`chartSpecializationCone`): on a K-injective complex `I`, the image of the mapping cone of
`i^* I ⟶ i^* j_* j^* I`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Pretriangulated MonoidalCategory

open scoped CategoryTheory.Functor CategoryTheory.Obj

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric

attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

open Langlands.CategoryTheory (FunctorialCone)

open Langlands.DerivedCone

variable {k : Type u} [Field k]

/-- The projection from the geometric generic fibre of a strict chart to the chart is weakly
étale, if the generic points of the strict target trait are. -/
theorem weaklyEtale_traitNearbyModel_j (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})
    {A : Type u} [CommRing A] (ι : A →+* endStrictRing k) {X : Scheme.{u}}
    (f : X ⟶ Spec (.of A)) : WeaklyEtale (traitNearbyModel ι f).j := by
  obtain ⟨h₁, h₂⟩ := h k
  have h₃ : WeaklyEtale (pullback.fst (strictChartStructure ι f) (strictTraitGenericPoint k)) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @WeaklyEtale)
      (IsPullback.of_hasPullback (strictChartStructure ι f) (strictTraitGenericPoint k)).flip h₁
  have h₄ : WeaklyEtale (pullback.fst (strictChartGenericPoint ι f)
      (Spec.map (CommRingCat.ofHom
        (algebraMap (endUnramifiedField k) (endGenericClosure k))))) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @WeaklyEtale)
      (IsPullback.of_hasPullback (strictChartGenericPoint ι f) _).flip h₂
  have : MorphismProperty.IsStableUnderComposition (@WeaklyEtale : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  exact MorphismProperty.comp_mem _ _ _ h₄ h₃

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- Pullback of module objects along a weakly étale morphism preserves K-injective complexes: it
is right adjoint to the exact extension by zero. -/
theorem preservesKInjectiveComplexes_upperStar {V U : Scheme.{u}} (g : V ⟶ U) [WeaklyEtale g] :
    ((g)^*⟦Λ⟧).PreservesKInjectiveComplexes :=
  (weaklyEtaleLowerShriekUpperStarAdjunction Λ g).preservesKInjectiveComplexes

/-- The unit of the derived adjunction `Lg^* ⊣ Rg_*` on the homotopy category, in terms of the
unit of `g^* ⊣ g_*`. -/
theorem derivedUpperStarLowerStarAdjunction_unit_fac {V U : Scheme.{u}} (g : V ⟶ U)
    (Y : HomotopyCategory (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology U) Ab.{u + 1})
      (condensedRingObj Λ U)) (ComplexShape.up ℤ)) :
    (derivedUpperStarLowerStarAdjunction Λ g).unit.app (DerivedCategory.Qh.obj Y) ≫
        R((g)_*⟦Λ⟧).map ((asIso ((g)^*⟦Λ⟧).leftDerivedFunctorCounit).hom.app Y) =
      DerivedCategory.Qh.map (((upperStarLowerStarAdjunction Λ g).mapHomotopyCategory
          (ComplexShape.up ℤ)).unit.app Y) ≫
        ((g)_*⟦Λ⟧).rightDerivedFunctorUnit.app
          ((((g)^*⟦Λ⟧).mapHomotopyCategory (ComplexShape.up ℤ)).obj Y) :=
  ((upperStarLowerStarAdjunction Λ g).mapHomotopyCategory (ComplexShape.up ℤ)).derivedη_fac_app
    (HomotopyCategory.quasiIso _ (ComplexShape.up ℤ)) ((g)^*⟦Λ⟧).leftDerivedFunctorCounit
    ((g)_*⟦Λ⟧).rightDerivedFunctorUnit Y

variable {A : Type u} [CommRing A] {ι : A →+* endStrictRing k} {X : Scheme.{u}}
  (f : X ⟶ Spec (.of A))

/-- The cone triangles of specialization: the derived cone triangle of the unit of `j^* ⊣ j_*`
followed by `i^*`, on the derived category of the chart. -/
def chartConeTriangle :=
  derivedConeTriangle (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
    (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j))

theorem chartConeTriangle_distinguished
    (K : DerivedCategory (CategoryTheory.Mod
      (Sheaf (Scheme.ProEt.topology (traitNearbyModel ι f).total) Ab.{u + 1})
      (condensedRingObj Λ (traitNearbyModel ι f).total))) :
    (chartConeTriangle Λ f).obj K ∈ distTriang _ :=
  derivedConeTriangle_distinguished (whiskeredUnit (((traitNearbyModel ι f).i)^*⟦Λ⟧)
    (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)) K

/-- The first vertex of the cone triangles of specialization is `Li^*`. -/
def chartConeTriangleπ₁Iso :
    chartConeTriangle Λ f ⋙ Triangle.π₁ ≅ L(((traitNearbyModel ι f).i)^*⟦Λ⟧) :=
  unitConeπ₁Iso (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)

section

variable (h : StrictTraitGenericPointsWeaklyEtaleStatement.{u})

/-- The second vertex of the cone triangles of specialization is the nearby cycles functor. -/
def chartConeTriangleπ₂Iso :
    chartConeTriangle Λ f ⋙ Triangle.π₂ ≅ (traitNearbyModel ι f).nearbyCycles Λ :=
  haveI := weaklyEtale_traitNearbyModel_j h ι f
  haveI := preservesKInjectiveComplexes_upperStar Λ (traitNearbyModel ι f).j
  unitConeπ₂Iso (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (asIso (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit)

/-- Under the identifications of the first two vertices, the first morphism of the cone triangles
is specialization. -/
theorem chartConeTriangle_mor₁ :
    Functor.whiskerLeft (chartConeTriangle Λ f) Triangle.π₁Toπ₂ ≫
        (chartConeTriangleπ₂Iso Λ f h).hom =
      (chartConeTriangleπ₁Iso Λ f).hom ≫ chartSpecializationNatTrans Λ (ι := ι) f := by
  have := weaklyEtale_traitNearbyModel_j h ι f
  have := preservesKInjectiveComplexes_upperStar Λ (traitNearbyModel ι f).j
  have hs : derivedSpecialization L(((traitNearbyModel ι f).i)^*⟦Λ⟧)
      (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j) =
      chartSpecializationNatTrans Λ (ι := ι) f :=
    NatTrans.ext (funext fun K => (chartSpecialization_eq Λ f K).symm)
  exact (unitCone_mor₁ (upperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (asIso (((traitNearbyModel ι f).i)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (asIso (((traitNearbyModel ι f).j)^*⟦Λ⟧).leftDerivedFunctorCounit)
    (derivedUpperStarLowerStarAdjunction Λ (traitNearbyModel ι f).j)
    (derivedUpperStarLowerStarAdjunction_unit_fac Λ (traitNearbyModel ι f).j)).trans
      (congrArg (_ ≫ ·) hs)

/-- **The functorial cone of specialization on a strict chart.** -/
def chartSpecializationCone : FunctorialCone (chartSpecializationNatTrans Λ (ι := ι) f) :=
  FunctorialCone.ofTriangleFunctor (chartConeTriangle Λ f) (chartConeTriangleπ₁Iso Λ f)
    (chartConeTriangleπ₂Iso Λ f h) (chartConeTriangle_mor₁ Λ f h)
    (chartConeTriangle_distinguished Λ f)

end

end Langlands.Henniart.Laumon
