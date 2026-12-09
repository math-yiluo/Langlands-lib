import Langlands.Geometry.EtaleCorrespondenceCoefficientRefinement
import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.EtaleSectionPullbackIso

/-! # Base change at agreement points of a correspondence -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Opposite
open EtaleDerivedSections EtaleDerivedGlobalPullback EtaleInverseImage
open EtaleCorrespondenceCoefficientRefinement

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R

section AgreementPoint

variable {X X' C C' Z Z' : Scheme.{u}} {p : X' ⟶ X} {q : C' ⟶ C} {r : Z' ⟶ Z}
variable {a b : C ⟶ X} {a' b' : C' ⟶ X'} {z : Z ⟶ C} {z' : Z' ⟶ C'}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- The coefficient endomorphism at a point at which the two legs agree. -/
def agreementPointOperator (v : S ⋙ I[b] ⟶ S ⋙ I[a]) (z : Z ⟶ C)
    (h : z ≫ a = z ≫ b) : (S ⋙ I[a]) ⋙ I[z] ⟶ (S ⋙ I[a]) ⋙ I[z] :=
  Functor.whiskerLeft S (inverseImageSquare R a b z z h).hom ≫ Functor.whiskerRight v I[z]

/-- Successive comparison of inverse images along the leg and the point. -/
def agreementPointPullbackIso (S : ℕᵒᵖ ⥤ ModuleSheaf X R)
    (ha : a' ≫ p = q ≫ a) (hz : z' ≫ q = r ≫ z) :
    ((S ⋙ I[p]) ⋙ I[a']) ⋙ I[z'] ≅ ((S ⋙ I[a]) ⋙ I[z]) ⋙ I[r] :=
  Functor.isoWhiskerRight
    (Functor.associator S I[p] I[a'] ≪≫
      Functor.isoWhiskerLeft S (inverseImageSquare R p a a' q ha) ≪≫
      (Functor.associator S I[a] I[q]).symm) I[z'] ≪≫
    Functor.associator (S ⋙ I[a]) I[q] I[z'] ≪≫
    Functor.isoWhiskerLeft (S ⋙ I[a]) (inverseImageSquare R q z z' r hz) ≪≫
    (Functor.associator (S ⋙ I[a]) I[z] I[r]).symm

private theorem agreementPointPullbackIso_hom_app (ha : a' ≫ p = q ≫ a)
    (hz : z' ≫ q = r ≫ z) (n : ℕᵒᵖ) :
    (agreementPointPullbackIso S ha hz).hom.app n =
      I[z'].map ((inverseImageSquare R p a a' q ha).hom.app (S.obj n)) ≫
        (inverseImageSquare R q z z' r hz).hom.app (I[a].obj (S.obj n)) := by
  simp only [agreementPointPullbackIso, Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom, Functor.whiskerRight_app,
    Functor.whiskerLeft_app, Functor.associator_hom_app, Functor.associator_inv_app,
    Functor.comp_obj, Category.id_comp, Category.comp_id]

@[reassoc]
private theorem agreementSquare_comp (h : z ≫ a = z ≫ b) (L : ModuleSheaf X R) :
    (inverseImageSquare R a b z z h).hom.app L ≫ (inverseImageComp R b z).hom.app L =
      (inverseImageComp R a z).hom.app L ≫ (inverseImageCongr R h).hom.app L := by
  simp only [inverseImageSquare, projectionInverseImageIso, Iso.trans_hom, Iso.symm_hom,
    NatTrans.comp_app, Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

private theorem agreementSquare_congr {f g : Z ⟶ X} {f' g' : Z' ⟶ X'}
    (h : f = g) (h' : f' = g') (hf : f' ≫ p = r ≫ f) (hg : g' ≫ p = r ≫ g)
    (L : ModuleSheaf X R) :
    (inverseImageCongr R h').hom.app (I[p].obj L) ≫ (inverseImageSquare R p g g' r hg).hom.app L =
      (inverseImageSquare R p f f' r hf).hom.app L ≫ I[r].map ((inverseImageCongr R h).hom.app L) := by
  cases h
  cases h'
  simp only [inverseImageCongr_refl, Iso.refl_hom, NatTrans.id_app, Category.id_comp]
  rw [I[r].map_id]
  exact (Category.comp_id ((inverseImageSquare R p f f' r hf).hom.app L)).symm

@[reassoc]
private theorem agreementSquare_baseChange (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b)
    (hz : z' ≫ q = r ≫ z) (h : z ≫ a = z ≫ b) (h' : z' ≫ a' = z' ≫ b') (n : ℕᵒᵖ) :
    (inverseImageSquare R a' b' z' z' h').hom.app (I[p].obj (S.obj n)) ≫
        (agreementPointPullbackIso S hb hz).hom.app n =
      (agreementPointPullbackIso S ha hz).hom.app n ≫
        I[r].map ((inverseImageSquare R a b z z h).hom.app (S.obj n)) := by
  have haₚ : (z' ≫ a') ≫ p = r ≫ z ≫ a := by rw [Category.assoc, ha, ← Category.assoc, hz, Category.assoc]
  have hbₚ : (z' ≫ b') ≫ p = r ≫ z ≫ b := by rw [Category.assoc, hb, ← Category.assoc, hz, Category.assoc]
  let L := S.obj n
  have hpa : (agreementPointPullbackIso S ha hz).hom.app n ≫
        I[r].map ((inverseImageComp R a z).hom.app L) =
      (inverseImageComp R a' z').hom.app (I[p].obj L) ≫
        (inverseImageSquare R p (z ≫ a) (z' ≫ a') r haₚ).hom.app L := by
    rw [agreementPointPullbackIso_hom_app, Category.assoc]
    exact inverseImageSquare_comp R p a a' q ha z z' r hz haₚ L
  have hpb : (agreementPointPullbackIso S hb hz).hom.app n ≫
        I[r].map ((inverseImageComp R b z).hom.app L) =
      (inverseImageComp R b' z').hom.app (I[p].obj L) ≫
        (inverseImageSquare R p (z ≫ b) (z' ≫ b') r hbₚ).hom.app L := by
    rw [agreementPointPullbackIso_hom_app, Category.assoc]
    exact inverseImageSquare_comp R p b b' q hb z z' r hz hbₚ L
  let E := I[r].mapIso ((inverseImageComp R b z).app L)
  apply (Iso.cancel_iso_hom_right _ _ E).mp
  simp only [E, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  rw [hpb, agreementSquare_comp_assoc, ← I[r].map_comp, agreementSquare_comp, I[r].map_comp,
    reassoc_of% hpa, agreementSquare_congr h h' haₚ hbₚ]

/-- Agreement-point coefficient endomorphisms commute with base change. -/
theorem agreementPointOperator_baseChange (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b)
    (hz : z' ≫ q = r ≫ z) (h : z ≫ a = z ≫ b) (h' : z' ≫ a' = z' ≫ b')
    (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    agreementPointOperator (correspondenceCoefficient ha hb v) z' h' ≫
        (agreementPointPullbackIso S ha hz).hom =
      (agreementPointPullbackIso S ha hz).hom ≫
        Functor.whiskerRight (agreementPointOperator v z h) I[r] := by
  refine NatTrans.ext (funext fun n => ?_)
  let A := (inverseImageSquare R p a a' q ha).app (S.obj n)
  let B := (inverseImageSquare R p b b' q hb).app (S.obj n)
  let Q := inverseImageSquare R q z z' r hz
  have hv := Q.hom.naturality (v.app n)
  simp only [Functor.comp_map, Functor.comp_obj] at hv
  simp only [agreementPointOperator, correspondenceCoefficient, NatTrans.comp_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Functor.map_comp, Category.assoc]
  change _ ≫ I[z'].map B.hom ≫ I[z'].map (I[q].map (v.app n)) ≫
      I[z'].map A.inv ≫ (agreementPointPullbackIso S ha hz).hom.app n = _
  have hA : (agreementPointPullbackIso S ha hz).hom.app n =
      I[z'].map A.hom ≫ Q.hom.app (I[a].obj (S.obj n)) :=
    agreementPointPullbackIso_hom_app ha hz n
  have hB : (agreementPointPullbackIso S hb hz).hom.app n =
      I[z'].map B.hom ≫ Q.hom.app (I[b].obj (S.obj n)) :=
    agreementPointPullbackIso_hom_app hb hz n
  nth_rw 1 [hA]
  rw [← I[z'].map_comp_assoc A.inv A.hom, A.inv_hom_id, I[z'].map_id, Category.id_comp,
    hv, ← reassoc_of% hB]
  exact agreementSquare_baseChange_assoc ha hb hz h h' n _

/-- An isomorphism of point sources preserves the trace of the transported
agreement-point operator. -/
theorem agreementPointTrace_baseChange (K : Type u) [Field K] [Algebra R K]
    (e : Z' ≅ Z) (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b)
    (hz : z' ≫ q = e.hom ≫ z) (h : z ≫ a = z ≫ b) (h' : z' ≫ a' = z' ≫ b')
    (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    lambdaTrace K (Functor.whiskerRight
      (agreementPointOperator (correspondenceCoefficient ha hb v) z' h') (sections Z' R)) =
    lambdaTrace K (Functor.whiskerRight (agreementPointOperator v z h) (sections Z R)) := by
  let P := agreementPointOperator v z h
  let pullback := Functor.whiskerRight (Functor.whiskerRight P I[e.hom]) (sections Z' R)
  trans lambdaTrace K pullback
  · apply trace_baseChange_limMap_eq_of_intertwines K
      (Functor.isoWhiskerRight (agreementPointPullbackIso S ha hz) (sections Z' R))
    simpa only [pullback, P, Functor.isoWhiskerRight_hom, ← Functor.whiskerRight_comp] using
      congrArg (fun t => Functor.whiskerRight t (sections Z' R))
        (agreementPointOperator_baseChange ha hb hz h h' v)
  · symm
    apply trace_baseChange_limMap_eq_of_intertwines K
      (Functor.isoWhiskerLeft ((S ⋙ I[a]) ⋙ I[z]) (sectionsPullbackIso (R := R) e) ≪≫
        (Functor.associator _ _ _).symm)
    refine NatTrans.ext (funext fun n => ?_)
    simpa only [pullback, Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom,
      NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerLeft_app,
      Functor.whiskerRight_app, Functor.comp_map, Category.comp_id] using
      (sectionsPullbackIso (R := R) e).hom.naturality (P.app n)

end AgreementPoint

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
