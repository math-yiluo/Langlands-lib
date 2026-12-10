import Langlands.Geometry.EtaleStrictLocalSections
import Langlands.Geometry.EtaleFrobeniusFieldAction

/-! # Point sections of pulled-back coefficient diagrams -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {X Y Z : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Q" => sections Z R

/-- Identify sections of successively pulled-back coefficients with sections
of the pullback along the composite point of the model. -/
def modelPointSectionsIso (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (p : Y ⟶ X) (x : Z ⟶ Y) {y : Z ⟶ X} (h : x ≫ p = y) :
    ((S ⋙ I[p]) ⋙ I[x]) ⋙ Q ≅ (S ⋙ I[y]) ⋙ Q :=
  isoWhiskerRight ((Functor.associator S I[p] I[x]) ≪≫
    isoWhiskerLeft S (projectionInverseImageIso R p y x h)) Q

private theorem modelPointSectionsIso_hom_app (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (p : Y ⟶ X) (x : Z ⟶ Y) {y : Z ⟶ X} (h : x ≫ p = y) (m : ℕᵒᵖ) :
    (modelPointSectionsIso S p x h).hom.app m =
      (Q).map ((projectionInverseImageIso R p y x h).hom.app (S.obj m)) := by
  simp only [modelPointSectionsIso, isoWhiskerRight_hom, Iso.trans_hom,
    whiskerRight_app, NatTrans.comp_app, associator_hom_app, isoWhiskerLeft_hom,
    whiskerLeft_app, Category.id_comp]

set_option maxHeartbeats 1500000 in
/-- The point action commutes with the identification of successively
pulled-back coefficients with coefficients pulled back along the composite. -/
theorem modelPointSectionsIso_equivariant (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (p : Y ⟶ X) (x : Z ⟶ Y) {y : Z ⟶ X} (h : x ≫ p = y)
    (a : Z ⟶ Z) (hx : a ≫ x = x) (hy : a ≫ y = y) :
    pointSectionsPullback (S ⋙ I[p]) x a hx ≫ (modelPointSectionsIso S p x h).hom =
      (modelPointSectionsIso S p x h).hom ≫ pointSectionsPullback S y a hy := by
  refine NatTrans.ext (funext fun m => ?_)
  change (modelSectionsPullback (S ⋙ I[p]) a hx).app m ≫ _ =
    _ ≫ (modelSectionsPullback S a hy).app m
  simp only [modelSectionsPullback_app, modelPointSectionsIso_hom_app,
    sectionsPullbackWithCoefficients, Functor.comp_obj]
  let G := S.obj m
  let α := (projectionInverseImageIso R p y x h).hom.app G
  have hn := (sectionsPullback a R).naturality α
  change (Q).map α ≫ (sectionsPullback a R).app ((I[y]).obj G) =
    (sectionsPullback a R).app ((I[x]).obj ((I[p]).obj G)) ≫ (Q).map ((I[a]).map α) at hn
  rw [Category.assoc, reassoc_of% hn, ← (Q).map_comp, ← (Q).map_comp,
    projectionInverseImageIso_paste R p y y x a x h hy h hx G]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
