import Langlands.Geometry.EtaleSectionPullbackCoherence

/-! # Section pullback along a scheme isomorphism -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleDerivedGlobalPullback

open _root_.AlgebraicGeometry CategoryTheory
open EtaleDerivedSections EtaleInverseImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

/-- The actual geometric pullback of global sections along a scheme isomorphism
is invertible. -/
def sectionsPullbackIso {X Y : Scheme.{u}} (e : X ≅ Y) :
    sections Y R ≅ inverseImage e.hom R ⋙ sections X R := by
  letI : (inverseImage e.hom R).IsEquivalence :=
    Functor.IsEquivalence.mk' (inverseImage e.inv R)
      ((inverseImageId R Y).symm ≪≫ (inverseImageCongr R e.inv_hom_id).symm ≪≫
        (inverseImageComp R e.hom e.inv).symm)
      (inverseImageComp R e.inv e.hom ≪≫ inverseImageCongr R e.hom_inv_id ≪≫
        inverseImageId R X)
  exact (sections Y R).leftUnitor.symm ≪≫
    Functor.isoWhiskerRight (asIso (inverseImageAdjunction e.hom R).unit) (sections Y R) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (EtaleDerivedDirectImage.directImageSectionsIso e.hom R)

@[simp]
theorem sectionsPullbackIso_hom {X Y : Scheme.{u}} (e : X ≅ Y) :
    (sectionsPullbackIso (R := R) e).hom = sectionsPullback e.hom R := rfl

end Langlands.Geometry.EtaleDerivedGlobalPullback
