import Langlands.Geometry.EtaleDerivedGlobalCoherence
import Langlands.Geometry.DerivedSingletonComparison
import Langlands.Geometry.FunctorPullbackComparison

/-! # Identity of derived pullback on singleton sheaves and their cohomology -/

noncomputable section

universe u wX wZ wV wR

namespace Langlands.Geometry.EtaleDerivedInverseImage

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleInverseImage EtaleDerivedSections HomologicalComplex

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Z V : Scheme.{u}} (R : Type u) [CommRing R]
variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]

/-- On every actual singleton, the derived identity comparison is the ordinary
geometric identity transported through the existing singleton comparison. -/
@[reassoc] theorem functorId_hom_app_single (n : ℤ) (F : ModuleSheaf X R) :
    (functorId R X).hom.app ((DerivedCategory.singleFunctor (ModuleSheaf X R) n).obj F) =
      (singleIso (𝟙 X) R n).hom.app F ≫
        (DerivedCategory.singleFunctor (ModuleSheaf X R) n).map
          ((inverseImageId R X).hom.app F) := by
  exact DerivedSingletonComparison.identity_hom_app_single (inverseImage (𝟙 X) R)
    (inverseImageId R X) (functorId R X) (functorId_hom_app_Q R) n F

/-- The same actual singleton identity in the bounded-below derived category. -/
@[reassoc] theorem plusFunctorId_hom_app_single (n : ℤ) (F : ModuleSheaf X R) :
    (plusFunctorId R X).hom.app
        ((DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) n).obj F) =
      (plusSingleIso (𝟙 X) R n).hom.app F ≫
        (DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) n).map
          ((inverseImageId R X).hom.app F) := by
  apply (DerivedCategory.Plus.ι (C := ModuleSheaf X R)).map_injective
  simp only [plusFunctorId, plusSingleIso, NatIso.ofComponents_hom_app,
    Iso.app_hom, Functor.preimageIso_hom, Functor.map_preimage, Functor.map_comp]
  exact functorId_hom_app_single R n F

end Langlands.Geometry.EtaleDerivedInverseImage

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open EtaleInverseImage EtaleDerivedSections EtaleDerivedInverseImage

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {X Z V : Scheme.{u}} (R : Type u) [CommRing R]
variable [HasDerivedCategory.{wX} (ModuleSheaf X R)]
  [HasDerivedCategory.{wR} (ModuleCat.{u} R)]

/-- Identity on derived sections of every actual coefficient sheaf. -/
@[reassoc] theorem sheafDerivedPullback_id (F : ModuleSheaf X R) :
    (sheafDerivedPullback (𝟙 X) R).app F ≫
      (EtaleDerivedSectionsPlus.derivedSections X R).map
        ((inverseImageId R X).hom.app F) = 𝟙 _ := by
  exact FunctorPullbackComparison.restrictPullback_id
    (S := DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) 0)
    (P := EtaleDerivedSectionsPlus.rightDerivedFunctor X R)
    (f := inverseImage (𝟙 X) R) (F := plusFunctor (𝟙 X) R)
    (derivedPullback (𝟙 X) R) (plusSingleIso (𝟙 X) R 0).hom
    (inverseImageId R X).hom (plusFunctorId R X).hom F
    (plusFunctorId_hom_app_single R 0 F) (derivedPullback_id R _)

/-- Identity for ordinary small-etale cohomology in every nonnegative degree. -/
@[reassoc] theorem cohomologyPullback_id (q : ℕ) (F : ModuleSheaf X R) :
    (cohomologyPullback (𝟙 X) R q).app F ≫
      (cohomology X R q).map ((inverseImageId R X).hom.app F) = 𝟙 _ := by
  have hn := (EtaleDerivedSectionsPlus.homologyNatIso X R q).hom.naturality
    ((inverseImageId R X).hom.app F)
  dsimp only [Functor.comp_map] at hn
  simp only [cohomologyPullback, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp,
    Category.assoc]
  rw [← hn, ← Functor.map_comp_assoc, sheafDerivedPullback_id,
    CategoryTheory.Functor.map_id,
    Category.id_comp]
  dsimp only [Functor.id_obj]
  exact Iso.inv_hom_id_app _ _

end Langlands.Geometry.EtaleDerivedGlobalPullback
