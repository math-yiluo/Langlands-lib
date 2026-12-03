import Langlands.Geometry.EtaleDerivedGlobalCoherence
import Langlands.Geometry.EtaleDerivedSingletonComposition
import Langlands.Geometry.FunctorPullbackComparison

/-! # Composition of derived pullback on sheaves -/

noncomputable section

universe u wX wZ wV wR

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleInverseImage EtaleDerivedSections EtaleDerivedInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Z V : Scheme.{u}} (R : Type u) [CommRing R]
variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

variable [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wV} (ModuleSheaf V R)]

/-- Composition on derived sections of every actual coefficient sheaf, with
its constructed ordinary geometric coefficient comparison. -/
@[reassoc] theorem sheafDerivedPullback_comp (f : Z ⟶ X) (g : V ⟶ Z)
    (F : ModuleSheaf X R) :
    (sheafDerivedPullback f R).app F ≫
      (sheafDerivedPullback g R).app ((inverseImage f R).obj F) ≫
      (EtaleDerivedSectionsPlus.derivedSections V R).map
        ((inverseImageComp R f g).hom.app F) =
    (sheafDerivedPullback (g ≫ f) R).app F := by
  exact FunctorPullbackComparison.restrictPullback_comp
    (S₁ := DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) 0)
    (S₂ := DerivedCategory.Plus.singleFunctor (ModuleSheaf Z R) 0)
    (S₃ := DerivedCategory.Plus.singleFunctor (ModuleSheaf V R) 0)
    (P₁ := EtaleDerivedSectionsPlus.rightDerivedFunctor X R)
    (P₂ := EtaleDerivedSectionsPlus.rightDerivedFunctor Z R)
    (P₃ := EtaleDerivedSectionsPlus.rightDerivedFunctor V R)
    (f := inverseImage f R) (g := inverseImage g R) (h := inverseImage (g ≫ f) R)
    (F := plusFunctor f R) (G := plusFunctor g R) (H := plusFunctor (g ≫ f) R)
    (derivedPullback f R) (derivedPullback g R) (derivedPullback (g ≫ f) R)
    (plusSingleIso f R 0).hom (plusSingleIso g R 0).hom (plusSingleIso (g ≫ f) R 0).hom
    (inverseImageComp R f g).hom (plusFunctorComp R f g).hom F
    (plusFunctorComp_hom_app_single R f g 0 F) (derivedPullback_comp R f g _)

end Langlands.Geometry.EtaleDerivedGlobalPullback
