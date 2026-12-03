import Langlands.Geometry.EtaleDerivedInverseImageCoherence
import Langlands.Geometry.DerivedSingletonComparison

/-! # Geometric composition on singleton coefficients -/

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

variable [HasDerivedCategory.{wZ} (ModuleSheaf Z R)]
  [HasDerivedCategory.{wV} (ModuleSheaf V R)]

/-- Singleton compatibility of actual derived geometric composition. -/
@[reassoc] theorem functorComp_hom_app_single (f : Z ⟶ X) (g : V ⟶ Z)
    (n : ℤ) (F : ModuleSheaf X R) :
    (functorComp R f g).hom.app
        ((DerivedCategory.singleFunctor (ModuleSheaf X R) n).obj F) ≫
      (singleIso (g ≫ f) R n).hom.app F =
    (functor g R).map ((singleIso f R n).hom.app F) ≫
      (singleIso g R n).hom.app ((inverseImage f R).obj F) ≫
      (DerivedCategory.singleFunctor (ModuleSheaf V R) n).map
        ((inverseImageComp R f g).hom.app F) := by
  exact DerivedSingletonComparison.comp_hom_app_single (inverseImage f R) (inverseImage g R)
    (inverseImage (g ≫ f) R) (inverseImageComp R f g) (functorComp R f g)
    (functorComp_hom_app_Q R f g) n F

/-- The same singleton composition in the bounded-below derived category. -/
@[reassoc] theorem plusFunctorComp_hom_app_single (f : Z ⟶ X) (g : V ⟶ Z)
    (n : ℤ) (F : ModuleSheaf X R) :
    (plusFunctorComp R f g).hom.app
        ((DerivedCategory.Plus.singleFunctor (ModuleSheaf X R) n).obj F) ≫
      (plusSingleIso (g ≫ f) R n).hom.app F =
    (plusFunctor g R).map ((plusSingleIso f R n).hom.app F) ≫
      (plusSingleIso g R n).hom.app ((inverseImage f R).obj F) ≫
      (DerivedCategory.Plus.singleFunctor (ModuleSheaf V R) n).map
        ((inverseImageComp R f g).hom.app F) := by
  apply (DerivedCategory.Plus.ι (C := ModuleSheaf V R)).map_injective
  simp only [plusFunctorComp, plusSingleIso, NatIso.ofComponents_hom_app,
    Iso.app_hom, Functor.preimageIso_hom, Functor.map_preimage, Functor.map_comp]
  change (functorComp R f g).hom.app
      ((DerivedCategory.singleFunctor (ModuleSheaf X R) n).obj F) ≫
      (singleIso (g ≫ f) R n).hom.app F =
    (functor g R).map ((DerivedCategory.Plus.ι (C := ModuleSheaf Z R)).map
      ((plusSingleIso f R n).hom.app F)) ≫
      (singleIso g R n).hom.app ((inverseImage f R).obj F) ≫
      (DerivedCategory.singleFunctor (ModuleSheaf V R) n).map
        ((inverseImageComp R f g).hom.app F)
  simp only [plusSingleIso, NatIso.ofComponents_hom_app, Iso.app_hom,
    Functor.preimageIso_hom, Functor.map_preimage]
  exact functorComp_hom_app_single R f g n F

end Langlands.Geometry.EtaleDerivedInverseImage
