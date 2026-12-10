import Langlands.Geometry.EtaleFrobeniusLocalBaseChange

/-! # Base change of the local Frobenius operator -/

noncomputable section

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Functor Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R

variable {X X' C C' : Scheme.{u}} {p : X' ⟶ X} {q : C' ⟶ C}
variable {a b : C ⟶ X} {a' b' : C' ⟶ X'} {F : X ⟶ X} {F' : X' ⟶ X'}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X R}
variable {Ω Ω' : Type u} [Field Ω] [Field Ω']
variable {z : Spec (.of Ω) ⟶ C} {z' : Spec (.of Ω') ⟶ C'}

local notation "Q" => sections (Spec (CommRingCat.of Ω)) R
local notation "Q'" => sections (Spec (CommRingCat.of Ω')) R

/-- Inverse-image comparisons and pullback along an isomorphism of point
sources identify the two diagrams of coefficient modules at the points. -/
def localOperatorBaseChangeIso (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (ha : a' ≫ p = q ≫ a) (hz : z' ≫ q = e.hom ≫ z) :
    (((S ⋙ I[p]) ⋙ I[a']) ⋙ I[z']) ⋙ Q' ≅ ((S ⋙ I[a]) ⋙ I[z]) ⋙ Q :=
  isoWhiskerRight (agreementPointPullbackIso S ha hz) Q' ≪≫
    Functor.associator _ _ _ ≪≫ isoWhiskerLeft _ (sectionsPullbackIso (R := R) e).symm

/-- The pointwise comparison intertwines the Frobenius operators on the diagrams
of global sections of the coefficients pulled back to the two point sources. -/
theorem localOperator_baseChange (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b) (hf : F' ≫ p = p ≫ F)
    (hz : z' ≫ q = e.hom ≫ z) (h : z ≫ a = (z ≫ b) ≫ F)
    (h' : z' ≫ a' = (z' ≫ b') ≫ F')
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    localOperator (frobeniusCoefficientPullback hf φ) (correspondenceCoefficient ha hb v) z' h' ≫
        (localOperatorBaseChangeIso (S := S) e ha hz).hom =
      (localOperatorBaseChangeIso (S := S) e ha hz).hom ≫ localOperator φ v z h := by
  have ht : (b' ≫ F') ≫ p = q ≫ (b ≫ F) := by
    rw [Category.assoc, hf, ← Category.assoc b', hb, Category.assoc]
  have hzt := h.trans (Category.assoc z b F)
  have hz't := h'.trans (Category.assoc z' b' F')
  let ψ := frobeniusTwistedCoefficient φ v
  let P := agreementPointOperator ψ z hzt
  let A := isoWhiskerLeft ((S ⋙ I[a]) ⋙ I[z]) (sectionsPullbackIso (R := R) e) ≪≫
    (Functor.associator _ _ _).symm
  have hA : whiskerRight P Q ≫ A.hom =
      A.hom ≫ whiskerRight (whiskerRight P I[e.hom]) Q' := by
    refine NatTrans.ext (funext fun n => ?_)
    simpa only [A, Iso.trans_hom, Iso.symm_hom, isoWhiskerLeft_hom, NatTrans.comp_app,
      associator_inv_app, whiskerLeft_app, whiskerRight_app, Functor.comp_map, Category.comp_id]
      using (sectionsPullbackIso (R := R) e).hom.naturality (P.app n)
  have hB := congrArg (fun t => whiskerRight t Q')
    (agreementPointOperator_baseChange ha ht hz hzt hz't ψ)
  simp only [whiskerRight_comp] at hB
  rw [localOperator_eq_agreementPointOperator _ _ _ h' hz't,
    localOperator_eq_agreementPointOperator _ _ _ h hzt, ← frobeniusTwistedCoefficient_baseChange ha hb hf ht]
  change whiskerRight (agreementPointOperator (correspondenceCoefficient ha ht ψ) z' hz't) Q' ≫
      (whiskerRight (agreementPointPullbackIso S ha hz).hom Q' ≫ A.inv) =
    (whiskerRight (agreementPointPullbackIso S ha hz).hom Q' ≫ A.inv) ≫ whiskerRight P Q
  rw [← Category.assoc, hB, Category.assoc]
  apply (cancel_mono A.hom).mp
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hA, Iso.inv_hom_id_assoc, P]

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
