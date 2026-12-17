import Langlands.Ngo.ToralEquivarianceProof
import Langlands.Ngo.ToralDilationProof

/-! # Transporting toral dilations between root data -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open AlgebraicGeometry CategoryTheory Opposite
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj
universe u v w z z'

namespace Langlands.Ngo.ToralDilation

variable {S : Scheme.{u}}

@[instance_reducible] def pullAlong {V W : Over S} (e : V ≅ W) (α : SchemeAction (Gm S).toGrp W) :
    SchemeAction (Gm S).toGrp V :=
  schemeActionOfPointLaws (H := (Gm S).toGrp)
    ((Gm S).X ◁ e.hom ≫ α.hom ≫ e.inv)
    (by
      intro T x
      rw [lift_whiskerLeft_assoc, ← Category.assoc]
      change α.act 1 (x ≫ e.hom) ≫ e.inv = x
      rw [α.act_one, Category.assoc, e.hom_inv_id, Category.comp_id])
    (by
      intro T t t' x
      simp only [lift_whiskerLeft_assoc]
      simp only [← Category.assoc]
      change α.act (t * t') (x ≫ e.hom) ≫ e.inv =
        α.act t ((α.act t' (x ≫ e.hom) ≫ e.inv) ≫ e.hom) ≫ e.inv
      rw [α.act_mul, Category.assoc _ e.inv, e.inv_hom_id, Category.comp_id])

lemma pullAlong_act {V W T : Over S} (e : V ≅ W) (α : SchemeAction (Gm S).toGrp W)
    (t : T ⟶ (Gm S).X) (x : T ⟶ V) :
    (pullAlong e α).act t x = α.act t (x ≫ e.hom) ≫ e.inv := by
  change lift t x ≫ (Gm S).X ◁ e.hom ≫ α.hom ≫ e.inv = _
  rw [lift_whiskerLeft_assoc, ← Category.assoc]
  rfl

variable {R : Type u} [CommRing R] {I : Type v} {J : Type w}
  {X X' : Type u} [AddCommGroup X] [AddCommGroup X']
  {Y : Type z} {Y' : Type z'} [AddCommGroup Y] [AddCommGroup Y']
  {P : RootDatum I X Y} {Q : RootDatum J X' Y'} (e : RootPairing.Equiv P Q)
  {A : Type u} [CommRing A] [Algebra R A]

private lemma space_comp (x : toralAlgebra R X' →ₐ[R] A) :
    (algSpec (CommRingCat.of R)).map (CommAlgCat.ofHom x).op ≫ (toralSpaceIso R e).hom =
      (algSpec (CommRingCat.of R)).map
        (CommAlgCat.ofHom (x.comp (toralAlgebraEquiv R e).toAlgHom)).op :=
  ((algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom x).op
    (CommAlgCat.ofHom (toralAlgebraEquiv R e).toAlgHom).op).symm

private lemma linear_comp (t : A) (x : toralAlgebra R X' →ₐ[R] A) :
    dilateToralPoint t (x.comp (toralAlgebraEquiv R e).toAlgHom) =
      (dilateToralPoint t x).comp (toralAlgebraEquiv R e).toAlgHom := by
  apply toralAlgHom_ext
  intro y
  simp

variable [Finite I] [Finite J]

private lemma base_comp
    (x : (algSpec (CommRingCat.of R)).obj (op (CommAlgCat.of R A)) ⟶ toralBase R Q) :
    (toralBasePoints R P A).symm (x ≫ (toralBaseIso R e).hom) (rootDiscriminant R P) =
      (toralBasePoints R Q A).symm x (rootDiscriminant R Q) := by
  obtain ⟨c, rfl⟩ := (toralBasePoints R Q A).surjective x
  have hc : toralBasePoints R Q A c ≫ (toralBaseIso R e).hom =
      toralBasePoints R P A (c.comp (toralInvariantsEquiv R e).toAlgHom) :=
    ((algSpec (CommRingCat.of R)).map_comp (CommAlgCat.ofHom c).op
      (CommAlgCat.ofHom (toralInvariantsEquiv R e).toAlgHom).op).symm
  rw [hc, Equiv.symm_apply_apply, Equiv.symm_apply_apply, AlgHom.comp_apply,
    AlgEquiv.coe_toAlgHom, (toralEquivariance R _ _ _ _ _ _ _ _ e).2.2.1]

/-- Transport both actions using the contravariant isomorphisms of schemes. -/
def transport (δ : ToralDilation R P) : ToralDilation R Q where
  spaceAction := pullAlong (toralSpaceIso R e) δ.spaceAction
  baseAction := pullAlong (toralBaseIso R e) δ.baseAction
  linear B _ _ t x := by
    rw [pullAlong_act, space_comp, δ.linear, linear_comp,
      ← space_comp, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  equivariant t x := by
    rw [pullAlong_act, pullAlong_act]
    apply (cancel_mono (toralBaseIso R e).hom).mp
    rw [Category.assoc, ← (toralEquivariance R _ _ _ _ _ _ _ _ e).1, ← Category.assoc,
      Category.assoc _ (toralSpaceIso R e).inv, Iso.inv_hom_id, Category.comp_id,
      Category.assoc _ (toralBaseIso R e).inv, Iso.inv_hom_id, Category.comp_id,
      δ.equivariant, Category.assoc, (toralEquivariance R _ _ _ _ _ _ _ _ e).1, ← Category.assoc x]
  weight B _ _ t c := by
    rw [pullAlong_act, ← base_comp e (_ ≫ (toralBaseIso R e).inv), Category.assoc,
      Iso.inv_hom_id, Category.comp_id, ← Nat.card_congr e.indexEquiv]
    obtain ⟨b, hb⟩ := (toralBasePoints R P B).surjective
      (toralBasePoints R Q B c ≫ (toralBaseIso R e).hom)
    rw [← hb, δ.weight]
    have h := base_comp e (toralBasePoints R Q B c)
    rw [← hb, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at h
    rw [h]

theorem baseIso_inv (δ : ToralDilation R P) (δ' : ToralDilation R Q)
    {T : Over (Spec (CommRingCat.of R))} (t : T ⟶ (Gm (Spec (CommRingCat.of R))).X)
    (x : T ⟶ toralBase R P) :
    δ'.baseAction.act t (x ≫ (toralBaseIso R e).inv) =
      δ.baseAction.act t x ≫ (toralBaseIso R e).inv := by
  rw [show δ' = transport e δ from (toralDilation R _ _ _ Q).2.elim _ _]
  change (pullAlong _ _).act _ _ = _
  rw [pullAlong_act, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Langlands.Ngo.ToralDilation
