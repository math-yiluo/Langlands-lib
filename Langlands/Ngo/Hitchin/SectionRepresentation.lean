import Langlands.Ngo.Hitchin.Base
import Langlands.AlgebraicGeometry.AlgebraicSpace.SchemeBaseChange
import Langlands.AlgebraicGeometry.AlgebraicSpace.SpaceWeilRestrictionBaseChange

/-! # Change of base for a scheme of sections

The functor of Ngô §4.2.3 can be restricted to a new ground scheme by
pulling back both the curve and its coefficient scheme. The representing
scheme and universal section then change by the same pullback.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Ngo.Hitchin

variable {B B' : Scheme.{u}} {X : Over B} {X' : Over B'}
  {b : B' ⟶ B} {q : X'.left ⟶ X.left} (h : IsPullback q X'.hom X.hom b)

include h

/-- Restricting a family of parameters to the new ground scheme agrees
with taking parameters on the changed curve with pulled back coefficients. -/
def sectionBaseChangeIso (C : Over X.left) :
    (Over.map b).op ⋙ base X C ≅ base X' ((Over.pullback q).obj C) :=
  weilRestrictionBaseChangePresheafIso h ((schemeYoneda X.left).obj C) ≪≫
    isoWhiskerLeft (Over.pullback X'.hom).op (schemeYonedaBaseChangeIso q C).symm

variable {C : Over X.left} {A : Over B} {S' : Over B'}

/-- The map on parameters given by the canonical identification of the
curve families followed by the pullback adjunction for the coefficients. -/
def changeParameter (a : Parameter X C ((Over.map b).obj S')) :
    Parameter X' ((Over.pullback q).obj C) S' :=
  (Over.mapPullbackAdj q).homEquiv _ _ ((WeilRestrictionBaseChange.testIso h S').hom ≫ a)

theorem sectionBaseChangeIso_apply (a : Parameter X C ((Over.map b).obj S')) :
    parameterEquiv X' _ S' ((sectionBaseChangeIso h C).hom.app (op S') (ULift.up a)) =
      changeParameter h a := rfl

/-- Any scheme representing sections pulls back to a scheme representing
sections after an arbitrary cartesian change of the ground scheme. -/
def changeRepresentation (e : (schemeYoneda B).obj A ≅ base X C) :
    (schemeYoneda B').obj ((Over.pullback b).obj A) ≅ base X' ((Over.pullback q).obj C) :=
  representedBaseChangeIso b A e ≪≫ sectionBaseChangeIso h C

/-- The new evaluation is the old one pulled back along the projection
from the changed parameter scheme. -/
theorem evaluation_changeRepresentation (e : (schemeYoneda B).obj A ≅ base X C) :
    evaluation X' (changeRepresentation h e) =
      changeParameter h ((Over.pullback X.hom).map ((Over.mapPullbackAdj b).counit.app A) ≫
        evaluation X e) := by
  rw [evaluation_natural]
  rfl

/-- Classification after change of base is obtained by transposing the
original classifying map under the pullback adjunction. -/
theorem classify_changeParameter (e : (schemeYoneda B).obj A ≅ base X C)
    (a : Parameter X C ((Over.map b).obj S')) :
    classify X' (changeRepresentation h e) (changeParameter h a) =
      (Over.mapPullbackAdj b).homEquiv S' A (classify X e a) := by
  let t := (sectionBaseChangeIso h C).hom.app (op S') (ULift.up a)
  have ht := types_congr_hom ((sectionBaseChangeIso h C).hom_inv_id_app (op S')) (ULift.up a)
  change (sectionBaseChangeIso h C).inv.app (op S') t = ULift.up a at ht
  change (Over.mapPullbackAdj b).homEquiv S' A
    (classify X e (parameterEquiv X _ _ ((sectionBaseChangeIso h C).inv.app (op S') t))) = _
  rw [ht]
  rfl

end Langlands.Ngo.Hitchin
