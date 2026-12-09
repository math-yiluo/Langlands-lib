import Langlands.Geometry.EtaleCorrespondenceAgreementBaseChange

/-! # Base change of local Frobenius traces -/

noncomputable section

universe u

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Opposite
open EtaleDerivedSections EtaleInverseImage

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R]

local notation "I[" f "]" => inverseImage f R
local notation "compIso[" f "," g "]" => inverseImageComp R f g

variable {X X' C C' : Scheme.{u}} {p : X' ⟶ X} {q : C' ⟶ C}
variable {a b : C ⟶ X} {a' b' : C' ⟶ X'} {F : X ⟶ X} {F' : X' ⟶ X'}
variable {S : ℕᵒᵖ ⥤ ModuleSheaf X R}

/-- The coefficient map for the correspondence with second leg composed with
Frobenius. -/
def frobeniusTwistedCoefficient (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    S ⋙ I[b ≫ F] ⟶ S ⋙ I[a] :=
  Functor.whiskerLeft S (compIso[F, b]).inv ≫ Functor.whiskerRight φ I[b] ≫ v

/-- Transport the Frobenius structure across a commuting square. -/
def frobeniusCoefficientPullback (hf : F' ≫ p = p ≫ F) (φ : S ⋙ I[F] ⟶ S) :
    (S ⋙ I[p]) ⋙ I[F'] ⟶ S ⋙ I[p] :=
  Functor.whiskerLeft S (inverseImageSquare R p F F' p hf).hom ≫ Functor.whiskerRight φ I[p]

private theorem localFrobeniusSquare_eq {Z : Scheme.{u}} (z : Z ⟶ C)
    (h : z ≫ a = (z ≫ b) ≫ F) (ht : z ≫ a = z ≫ (b ≫ F)) (L : ModuleSheaf X R) :
    (inverseImageSquare R a F z (z ≫ b) h).hom.app L ≫
        (compIso[b, z]).inv.app (I[F].obj L) =
      (inverseImageSquare R a (b ≫ F) z z ht).hom.app L ≫ I[z].map ((compIso[F, b]).inv.app L) := by
  let E := I[z].mapIso ((compIso[F, b]).app L) ≪≫ (compIso[b ≫ F, z]).app L
  have hcomp := congrArg (fun t => t.app L) (inverseImageComp_assoc R F b z)
  simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app,
    Functor.associator_hom_app, Category.id_comp, Category.assoc] at hcomp
  apply (Iso.cancel_iso_hom_right _ _ E).mp
  simp only [E, Iso.trans_hom, Functor.mapIso_hom, Iso.app_hom, Category.assoc]
  nth_rw 1 [hcomp]
  rw [Iso.inv_hom_id_app_assoc, ← I[z].map_comp_assoc, Iso.inv_hom_id_app,
    I[z].map_id (I[b ≫ F].obj L), Category.id_comp]
  unfold inverseImageSquare projectionInverseImageIso
  simp only [Iso.trans_hom, Iso.symm_hom, NatTrans.comp_app, Category.assoc,
    Iso.inv_hom_id_app_assoc, Iso.inv_hom_id_app, Category.comp_id, inverseImageCongr_trans_app]

/-- The local Frobenius operator is the operator at the agreement point of the
twisted correspondence followed by taking sections. -/
theorem localOperator_eq_agreementPointOperator {Ω : Type u} [Field Ω]
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) (z : Spec (.of Ω) ⟶ C)
    (h : z ≫ a = (z ≫ b) ≫ F) (ht : z ≫ a = z ≫ (b ≫ F)) :
    localOperator φ v z h = Functor.whiskerRight
      (agreementPointOperator (frobeniusTwistedCoefficient φ v) z ht) (sections (Spec (.of Ω)) R) := by
  refine NatTrans.ext (funext fun n => ?_)
  simp only [localOperator, agreementPointOperator, frobeniusTwistedCoefficient,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  let L := S.obj n
  have hn := (compIso[b, z]).inv.naturality (φ.app n)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  let Q := sections (Spec (.of Ω)) R
  change Q.map _ = Q.map _
  apply congrArg Q.map
  rw [I[z].map_comp, I[z].map_comp, reassoc_of% hn, reassoc_of% (localFrobeniusSquare_eq z h ht L)]

/-- Transport of the twisted coefficient is obtained by transporting the
Frobenius structure and the original correspondence map. -/
theorem frobeniusTwistedCoefficient_baseChange (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b)
    (hf : F' ≫ p = p ≫ F) (ht : (b' ≫ F') ≫ p = q ≫ (b ≫ F))
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    correspondenceCoefficient ha ht (frobeniusTwistedCoefficient φ v) =
      frobeniusTwistedCoefficient (frobeniusCoefficientPullback hf φ)
        (correspondenceCoefficient ha hb v) := by
  refine NatTrans.ext (funext fun n => ?_)
  let L := S.obj n
  let J := (compIso[F', b']).app (I[p].obj L)
  let D := (inverseImageSquare R p (b ≫ F) (b' ≫ F') q ht).app L
  let B := inverseImageSquare R p b b' q hb
  let G := (inverseImageSquare R p F F' p hf).app L
  let A := (inverseImageSquare R p a a' q ha).app L
  have hp : I[b'].map G.hom ≫ B.hom.app (I[F].obj L) ≫
      I[q].map ((compIso[F, b]).hom.app L) = J.hom ≫ D.hom :=
    inverseImageSquare_comp R p F F' p hf b b' q hb ht L
  have hn := B.hom.naturality (φ.app n)
  simp only [Functor.comp_obj, Functor.comp_map] at hn
  simp only [frobeniusTwistedCoefficient, frobeniusCoefficientPullback, correspondenceCoefficient,
    NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
  change D.hom ≫ I[q].map ((compIso[F, b]).inv.app L ≫ I[b].map (φ.app n) ≫ v.app n) ≫ A.inv =
    J.inv ≫ I[b'].map (G.hom ≫ I[p].map (φ.app n)) ≫ B.hom.app L ≫ I[q].map (v.app n) ≫ A.inv
  apply (Iso.cancel_iso_hom_left J _ _).mp
  simp only [Functor.map_comp, Category.assoc, Iso.hom_inv_id_assoc]
  rw [← reassoc_of% hp, ← I[q].map_comp_assoc, ← I[q].map_comp_assoc,
    Category.assoc ((compIso[F, b]).hom.app L), Iso.hom_inv_id_app_assoc, reassoc_of% hn]

/-- The local trace is preserved after transporting the Frobenius coefficient,
the correspondence coefficient, and the geometric point. -/
theorem lambdaTrace_localOperator_baseChange (K : Type u) [Field K] [Algebra R K]
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b) (hf : F' ≫ p = p ≫ F)
    {z : Spec (.of Ω) ⟶ C} {z' : Spec (.of Ω') ⟶ C'} (hz : z' ≫ q = e.hom ≫ z)
    (h : z ≫ a = (z ≫ b) ≫ F) (h' : z' ≫ a' = (z' ≫ b') ≫ F')
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    lambdaTrace K (localOperator (frobeniusCoefficientPullback hf φ)
      (correspondenceCoefficient ha hb v) z' h') = lambdaTrace K (localOperator φ v z h) := by
  have ht : (b' ≫ F') ≫ p = q ≫ (b ≫ F) := by
    rw [Category.assoc, hf, ← Category.assoc b', hb, Category.assoc]
  have hzt := h.trans (Category.assoc z b F)
  have hz't := h'.trans (Category.assoc z' b' F')
  rw [localOperator_eq_agreementPointOperator _ _ _ h' hz't,
    localOperator_eq_agreementPointOperator _ _ _ h hzt, ← frobeniusTwistedCoefficient_baseChange ha hb hf ht]
  exact agreementPointTrace_baseChange K e ha ht hz hzt hz't (frobeniusTwistedCoefficient φ v)

section FixedPoints

variable {Ω Ω' : Type u} [Field Ω] [Field Ω']
variable {s : X ⟶ Spec (.of Ω)} {s' : X' ⟶ Spec (.of Ω')}

private def mapFixedPoints (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (ha : a' ≫ p = q ≫ a) (hb : b' ≫ p = q ≫ b) (hf : F' ≫ p = p ≫ F)
    (hs : s' ≫ e.hom = p ≫ s) (x : fixedPoints s' a' b' F') : fixedPoints s a b F := by
  refine ⟨e.inv ≫ x.1 ≫ q, ?_, ?_⟩
  · calc
      (e.inv ≫ x.1 ≫ q) ≫ a ≫ s = e.inv ≫ (x.1 ≫ a' ≫ s') ≫ e.hom := by
        simp only [Category.assoc, ← reassoc_of% ha, ← hs]
      _ = 𝟙 _ := by rw [x.2.1, Category.id_comp, Iso.inv_hom_id]
  · have hx : x.1 ≫ a' = x.1 ≫ b' ≫ F' := x.2.2.trans (Category.assoc _ _ _)
    simp only [Category.assoc, ← ha, ← reassoc_of% hb, ← hf, reassoc_of% hx]

/-- Commuting isomorphisms of the target, correspondence and geometric point
source give a bijection of fixed points. -/
def fixedPointsEquivOfIso (eX : X' ≅ X) (eC : C' ≅ C) (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (ha : a' ≫ eX.hom = eC.hom ≫ a) (hb : b' ≫ eX.hom = eC.hom ≫ b)
    (hf : F' ≫ eX.hom = eX.hom ≫ F) (hs : s' ≫ e.hom = eX.hom ≫ s) :
    fixedPoints s' a' b' F' ≃ fixedPoints s a b F := by
  have ha_inv : a ≫ eX.inv = eC.inv ≫ a' := by
    apply (cancel_mono eX.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, ha, Iso.inv_hom_id_assoc]
  have hb_inv : b ≫ eX.inv = eC.inv ≫ b' := by
    apply (cancel_mono eX.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hb, Iso.inv_hom_id_assoc]
  have hf_inv : F ≫ eX.inv = eX.inv ≫ F' := by
    apply (cancel_mono eX.hom).mp
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id, hf, Iso.inv_hom_id_assoc]
  have hs_inv : s ≫ e.inv = eX.inv ≫ s' := by
    apply (cancel_epi eX.hom).mp
    apply (cancel_mono e.hom).mp
    simp only [Category.assoc, Iso.hom_inv_id_assoc, Iso.inv_hom_id, Category.comp_id, hs]
  exact
    { toFun := mapFixedPoints e ha hb hf hs
      invFun := mapFixedPoints e.symm ha_inv hb_inv hf_inv hs_inv
      left_inv := fun _ => Subtype.ext (by simp [mapFixedPoints, Category.assoc])
      right_inv := fun _ => Subtype.ext (by simp [mapFixedPoints, Category.assoc]) }

/-- Transport across isomorphisms of schemes and of geometric point sources
preserves the sum of local Frobenius traces. -/
theorem fixedPointSum_eq_baseChange (K : Type u) [Field K] [Algebra R K]
    (eX : X' ≅ X) (eC : C' ≅ C) (e : Spec (.of Ω') ≅ Spec (.of Ω))
    (ha : a' ≫ eX.hom = eC.hom ≫ a) (hb : b' ≫ eX.hom = eC.hom ≫ b)
    (hf : F' ≫ eX.hom = eX.hom ≫ F) (hs : s' ≫ e.hom = eX.hom ≫ s)
    (φ : S ⋙ I[F] ⟶ S) (v : S ⋙ I[b] ⟶ S ⋙ I[a]) :
    fixedPointSum K s' (frobeniusCoefficientPullback hf φ) (correspondenceCoefficient ha hb v) =
      fixedPointSum K s φ v := by
  let g := fixedPointsEquivOfIso eX eC e ha hb hf hs
  unfold fixedPointSum
  rw [← finsum_comp_equiv g]
  apply finsum_congr
  intro x
  have hx : x.1 ≫ eC.hom = e.hom ≫ (g x).1 := by
    change _ = e.hom ≫ e.inv ≫ x.1 ≫ eC.hom
    rw [Iso.hom_inv_id_assoc]
  exact lambdaTrace_localOperator_baseChange K e ha hb hf hx (g x).2.2 x.2.2 φ v

end FixedPoints

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
