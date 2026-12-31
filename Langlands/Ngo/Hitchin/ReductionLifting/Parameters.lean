import Langlands.Ngo.Hitchin.ReductionLifting.SchemeEquation
import Langlands.AlgebraicGeometry.AffineQuotientPullback
import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-! # Square-zero parameter ideals on affine test schemes -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.SmoothLifting

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false

/-- Affine parameters with a square-zero thickening. -/
structure Param where
  C : CommRingCat.{u}
  I : Ideal C
  sq : SqZero I

namespace Param

variable (D : Param.{u}) {S : Scheme.{u}} {T U V W X : Over S}

abbrev red := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk D.I))

def Vanishes {A : Scheme.{u}} (a : A ⟶ Spec D.C) : Prop := ∃ b, a = b ≫ D.red

lemma Vanishes.pre {D : Param.{u}} {A B : Scheme.{u}} {a : A ⟶ Spec D.C}
    (h : D.Vanishes a) (f : B ⟶ A) : D.Vanishes (f ≫ a) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨f ≫ b, (Category.assoc _ _ _).symm⟩

/-- Equality on all points on which the parameter ideal vanishes. -/
def Agree (u : U.left ⟶ Spec D.C) (x y : U ⟶ X) : Prop :=
  ∀ ⦃T : Over S⦄ (a : T ⟶ U), D.Vanishes (a.left ≫ u) → a ≫ x = a ≫ y

variable {D} in
lemma Agree.pre {u : U.left ⟶ Spec D.C} {x y : U ⟶ X} (h : D.Agree u x y) (f : V ⟶ U) :
    D.Agree (f.left ≫ u) (f ≫ x) (f ≫ y) := by
  intro T a ha
  rw [← Category.assoc, ← Category.assoc]
  apply h
  change D.Vanishes ((a.left ≫ f.left) ≫ u)
  rwa [Category.assoc]

section Affine

variable (U : Over S) [IsAffine U.left] (u : U.left ⟶ Spec D.C)

def coord : D.C ⟶ Γ(U.left, ⊤) := (Scheme.Spec.preimage (X := .op Γ(U.left, ⊤))
  (Y := .op D.C) (U.left.isoSpec.inv ≫ u)).unop

lemma spec_coord : Spec.map (D.coord U u) = U.left.isoSpec.inv ≫ u :=
  Scheme.Spec.map_preimage (X := .op Γ(U.left, ⊤)) (Y := .op D.C) (U.left.isoSpec.inv ≫ u)

abbrev test : Test S where
  A := Γ(U.left, ⊤)
  s := U.left.isoSpec.inv ≫ U.hom
  I := D.I.map (D.coord U u).hom
  sq := D.sq.map _

def iso : (D.test U u).obj ≅ U := Over.isoMk U.left.isoSpec.symm rfl

abbrev inc : (D.test U u).closed ⟶ U := (D.test U u).j ≫ (D.iso U u).hom

lemma vanishes_inc : D.Vanishes ((D.inc U u).left ≫ u) := by
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient_map (D.coord U u).hom D.I)
  refine ⟨Spec.map (CommRingCat.ofHom (Ideal.quotientMap (D.test U u).I (D.coord U u).hom
    Ideal.le_comap_map)), ?_⟩
  change ((D.test U u).red ≫ U.left.isoSpec.inv) ≫ u = _
  rw [Category.assoc, ← D.spec_coord U u]
  exact h.w.symm

variable {U u} in
lemma factors {a : T ⟶ U} (ha : D.Vanishes (a.left ≫ u)) :
    ∃ b, b ≫ D.inc U u = a := by
  obtain ⟨c, hc⟩ := ha
  have h := isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_quotient_map (D.coord U u).hom D.I)
  have hw : c ≫ D.red = (a.left ≫ U.left.isoSpec.hom) ≫ Spec.map (D.coord U u) := by
    rw [D.spec_coord, Category.assoc, Iso.hom_inv_id_assoc, hc]
  let b := h.lift c (a.left ≫ U.left.isoSpec.hom) hw
  have hb : b ≫ (D.test U u).red = a.left ≫ U.left.isoSpec.hom := h.lift_snd _ _ _
  have hb' : b ≫ (D.inc U u).left = a.left := by
    change b ≫ (D.test U u).red ≫ U.left.isoSpec.inv = _
    rw [← Category.assoc, hb, Category.assoc, Iso.hom_inv_id, Category.comp_id]
  exact ⟨Over.homMk b (by rw [← Over.w (D.inc U u), ← Category.assoc, hb', Over.w]),
    Over.OverMorphism.ext hb'⟩

lemma agree_iff (x y : U ⟶ X) : D.Agree u x y ↔ D.inc U u ≫ x = D.inc U u ≫ y := by
  refine ⟨fun h => h _ (D.vanishes_inc U u), ?_⟩
  intro h T a ha
  obtain ⟨b, rfl⟩ := D.factors ha
  rw [Category.assoc b, Category.assoc b, h]

lemma agree_iff_same (x y : U ⟶ X) : D.Agree u x y ↔
    (D.test U u).Same ((D.iso U u).hom ≫ x) ((D.iso U u).hom ≫ y) := by
  rw [D.agree_iff, inc, Test.Same, Category.assoc, Category.assoc]

variable {U} [IsAffine V.left] (v : V.left ⟶ Spec D.C)

def map (f : V ⟶ U) : (D.test V v).obj ⟶ (D.test U u).obj :=
  (D.iso V v).hom ≫ f ≫ (D.iso U u).inv

lemma spec_map (f : V ⟶ U) : Spec.map f.left.appTop = (D.map u v f).left := by
  change _ = V.left.isoSpec.inv ≫ f.left ≫ U.left.isoSpec.hom
  rw [← Category.assoc, ← Scheme.isoSpec_inv_naturality, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]

lemma change (f : V ⟶ U) (hf : f.left ≫ u = v) :
    let : Algebra (D.test U u).A (D.test V v).A := f.left.appTop.hom.toAlgebra
    Test.Change (U := D.test U u) (U' := D.test V v) (D.map u v f) := by
  let : Algebra (D.test U u).A (D.test V v).A := f.left.appTop.hom.toAlgebra
  refine ⟨D.spec_map u v f, ?_⟩
  have hw : D.coord U u ≫ f.left.appTop = D.coord V v := by
    apply Spec.map_injective
    rw [Spec.map_comp, D.spec_coord, D.spec_coord, Scheme.isoSpec_inv_naturality_assoc, hf]
  change (D.I.map (D.coord U u).hom).map f.left.appTop.hom = D.I.map (D.coord V v).hom
  rw [Ideal.map_map, ← hw]
  rfl

lemma compatible (f : V ⟶ U) (hf : f.left ≫ u = v) :
    Test.Compatible (T := D.test U u) (U := D.test V v) (D.map u v f) := by
  have hv : D.Vanishes ((D.inc V v ≫ f).left ≫ u) := by
    change D.Vanishes (((D.inc V v).left ≫ f.left) ≫ u)
    rw [Category.assoc, hf]
    exact D.vanishes_inc V v
  obtain ⟨b, hb⟩ := D.factors hv
  refine ⟨b, ?_⟩
  rw [← cancel_mono (D.iso U u).hom, map]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  simpa only [inc, Category.assoc] using hb.symm

end Affine

open CategoryTheory.CartesianMonoidalCategory

section Comb

variable {Y : Over S} [IsAffine U.left] [IsAffine V.left] (u : U.left ⟶ Spec D.C)

def Comb (r s : Γ(U.left, ⊤)) (e x y z : U ⟶ X) : Prop :=
  (D.test U u).Comb r s ((D.iso U u).hom ≫ e) ((D.iso U u).hom ≫ x)
    ((D.iso U u).hom ≫ y) ((D.iso U u).hom ≫ z)

variable {D u} {r s : Γ(U.left, ⊤)} {e x y z : U ⟶ X}

lemma Comb.const (u : U.left ⟶ Spec D.C) (r s : Γ(U.left, ⊤)) (e : U ⟶ X) :
    D.Comb u r s e e e e := Test.Comb.const _ _ _

lemma Comb.post (h : D.Comb u r s e x y z) (f : X ⟶ Y) :
    D.Comb u r s (e ≫ f) (x ≫ f) (y ≫ f) (z ≫ f) := by
  unfold Param.Comb at *
  simpa only [Category.assoc] using h.post f

lemma Comb.pair {e' x' y' z' : U ⟶ Y} (h : D.Comb u r s e x y z)
    (h' : D.Comb u r s e' x' y' z') :
    D.Comb u r s (lift e e') (lift x x') (lift y y') (lift z z') := by
  unfold Param.Comb at *
  simpa only [comp_lift] using h.pair h'

lemma Comb.pre (h : D.Comb u r s e x y z) {v : V.left ⟶ Spec D.C} (a : V ⟶ U)
    (ha : a.left ≫ u = v) : D.Comb v (a.left.appTop.hom r) (a.left.appTop.hom s)
      (a ≫ e) (a ≫ x) (a ≫ y) (a ≫ z) := by
  unfold Param.Comb at *
  simpa only [Param.map, Category.assoc, Iso.inv_hom_id_assoc] using!
    h.pre (D.map u v a) (D.compatible u v a ha) _ (D.spec_map u v a)

variable (D) (w : W.left ⟶ Spec D.C) (a : U ⟶ W) (b : V ⟶ W)

/-- Preservation of combinations with coefficients on the common base. -/
def Preserves (F : (U ⟶ X) → (V ⟶ Y)) : Prop :=
  ∀ ⦃r s : Γ(W.left, ⊤)⦄ ⦃e x y z⦄, D.Comb (a.left ≫ w) (a.left.appTop.hom r)
    (a.left.appTop.hom s) e x y z → D.Comb (b.left ≫ w) (b.left.appTop.hom r)
      (b.left.appTop.hom s) (F e) (F x) (F y) (F z)

lemma pre_base {r s : Γ(W.left, ⊤)} (f : V ⟶ U) (hf : f ≫ a = b)
    (h : D.Comb (a.left ≫ w) (a.left.appTop.hom r) (a.left.appTop.hom s) e x y z) :
    D.Comb (b.left ≫ w) (b.left.appTop.hom r) (b.left.appTop.hom s)
      (f ≫ e) (f ≫ x) (f ≫ y) (f ≫ z) := by
  subst b
  have he := h.pre f (v := (f ≫ a).left ≫ w) (by rw [Over.comp_left, Category.assoc])
  rw [Over.comp_left, Scheme.Hom.comp_appTop]
  exact he

def onTest (F : (U ⟶ X) → (V ⟶ Y)) :
    ((D.test U (a.left ≫ w)).obj ⟶ X) → ((D.test V (b.left ≫ w)).obj ⟶ Y) :=
  fun x => (D.iso V (b.left ≫ w)).hom ≫ F ((D.iso U (a.left ≫ w)).inv ≫ x)

lemma preserves_test {F : (U ⟶ X) → (V ⟶ Y)} (h : D.Preserves w a b F) :
    let : Algebra Γ(W.left, ⊤) (D.test U (a.left ≫ w)).A := a.left.appTop.hom.toAlgebra
    let : Algebra Γ(W.left, ⊤) (D.test V (b.left ≫ w)).A := b.left.appTop.hom.toAlgebra
    Test.Preserves (U := D.test U (a.left ≫ w)) (V := D.test V (b.left ≫ w))
      Γ(W.left, ⊤) (D.onTest w a b F) := by
  intro _ _ r s e x y z hc
  apply h (r := r) (s := s)
  simpa only [Param.Comb, Iso.hom_inv_id_assoc] using! hc

end Comb

end Param
end Langlands.Ngo.Hitchin.ReductionLifting
