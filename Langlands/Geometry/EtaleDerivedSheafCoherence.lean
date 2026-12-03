import Langlands.Geometry.EtaleDerivedPullbackIdentityOnSheaves
import Langlands.Geometry.EtaleDerivedSheafPullbackComposition

/-! # Singleton and cohomology coherence for actual geometric pullback -/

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

/-- Successive pullback on derived sections of actual coefficient sheaves. -/
def compositeSheafDerivedPullback (f : Z ⟶ X) (g : V ⟶ Z) :
    EtaleDerivedSectionsPlus.derivedSections X R ⟶
      (inverseImage f R ⋙ inverseImage g R) ⋙
        EtaleDerivedSectionsPlus.derivedSections V R :=
  sheafDerivedPullback f R ≫
    Functor.whiskerLeft (inverseImage f R) (sheafDerivedPullback g R) ≫
    (Functor.associator _ _ _).inv

/-- The successive sheaf-derived transformation agrees with pullback along
the composite after the actual geometric coefficient identification. -/
theorem compositeSheafDerivedPullback_eq (f : Z ⟶ X) (g : V ⟶ Z) :
    compositeSheafDerivedPullback R f g ≫
      Functor.whiskerRight (inverseImageComp R f g).hom
        (EtaleDerivedSectionsPlus.derivedSections V R) =
    sheafDerivedPullback (g ≫ f) R := by
  exact FunctorPullbackComparison.composite_eq_of_app (sheafDerivedPullback f R)
    (sheafDerivedPullback g R) (sheafDerivedPullback (g ≫ f) R) (inverseImageComp R f g).hom
    (sheafDerivedPullback_comp R f g)

/-- Successive ordinary small-etale cohomology pullback, natural in the sheaf. -/
def compositeCohomologyPullback (f : Z ⟶ X) (g : V ⟶ Z) (q : ℕ) :
    cohomology X R q ⟶ (inverseImage f R ⋙ inverseImage g R) ⋙ cohomology V R q :=
  cohomologyPullback f R q ≫
    Functor.whiskerLeft (inverseImage f R) (cohomologyPullback g R q) ≫
    (Functor.associator _ _ _).inv

/-- Composition for ordinary small-etale cohomology in every nonnegative degree. -/
@[reassoc] theorem cohomologyPullback_comp (f : Z ⟶ X) (g : V ⟶ Z)
    (q : ℕ) (F : ModuleSheaf X R) :
    (cohomologyPullback f R q).app F ≫
      (cohomologyPullback g R q).app ((inverseImage f R).obj F) ≫
      (cohomology V R q).map ((inverseImageComp R f g).hom.app F) =
    (cohomologyPullback (g ≫ f) R q).app F := by
  have hn := (EtaleDerivedSectionsPlus.homologyNatIso V R q).hom.naturality
    ((inverseImageComp R f g).hom.app F)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hn
  simp only [cohomologyPullback, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Category.id_comp,
    Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← hn, ← Functor.map_comp_assoc, ← Functor.map_comp_assoc,
    Category.assoc, sheafDerivedPullback_comp]

/-- Equality of the natural successive cohomology transformation and the
existing pullback along the composite, through its actual coefficient map. -/
theorem compositeCohomologyPullback_eq (f : Z ⟶ X) (g : V ⟶ Z) (q : ℕ) :
    compositeCohomologyPullback R f g q ≫
      Functor.whiskerRight (inverseImageComp R f g).hom (cohomology V R q) =
    cohomologyPullback (g ≫ f) R q := by
  exact FunctorPullbackComparison.composite_eq_of_app (cohomologyPullback f R q)
    (cohomologyPullback g R q) (cohomologyPullback (g ≫ f) R q) (inverseImageComp R f g).hom
    (cohomologyPullback_comp R f g q)

end Langlands.Geometry.EtaleDerivedGlobalPullback
