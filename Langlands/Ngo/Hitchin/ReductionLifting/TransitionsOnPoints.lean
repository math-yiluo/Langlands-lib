import Langlands.Ngo.Hitchin.ReductionLifting.Comparison

/-! # Pointwise transition data and affine correction -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits hiding pair
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Hitchin.ReductionLifting

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {S : Scheme.{u}} {U V W Y Z T : Over S} {J K : GroupScheme S}

/-- Transition values on pairs of points over the same base point. -/
structure Transition (a : U ⟶ Y) (J : GroupScheme S) where
  val : ∀ {Z : Over S} (u v : Z ⟶ U), u ≫ a = v ≫ a → (Z ⟶ J.X)
  nat : ∀ {Z T : Over S} (t : T ⟶ Z) (u v : Z ⟶ U) (h : u ≫ a = v ≫ a)
    (h' : (t ≫ u) ≫ a = (t ≫ v) ≫ a), t ≫ val u v h = val (t ≫ u) (t ≫ v) h'

namespace Transition
open Cover
variable {a : U ⟶ Y} {b : V ⟶ W} (r : Transition a J)

def Law : Prop := ∀ ⦃Z : Over S⦄ (u v w : Z ⟶ U) (h : u ≫ a = v ≫ a) (k : v ≫ a = w ≫ a),
  r.val u v h * r.val v w k = r.val u w (h.trans k)

lemma Law.diag (hr : r.Law) (u : Z ⟶ U) : r.val u u rfl = 1 := by
  apply mul_left_cancel (a := r.val u u rfl)
  rw [hr u u u rfl rfl, mul_one]

lemma Law.inv (hr : r.Law) (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) :
    r.val u v h = (r.val v u h.symm)⁻¹ := by
  apply eq_inv_iff_mul_eq_one.mpr
  rw [hr u v u h h.symm, hr.diag]

def hom : Pair a ⟶ J.X := r.val (p₁ a) (p₂ a) (p₂_base a).symm

lemma eval (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) : pair a u v h ≫ r.hom = r.val u v h := by
  rw [hom, r.nat _ _ _ _ (by rw [pair, p₁, p₂, pullback.lift_fst, pullback.lift_snd, h])]
  simp only [pair, p₁, p₂, pullback.lift_fst, pullback.lift_snd]

lemma Law.cocycle (h : r.Law) : Cocycle a r.hom := by
  intro Z u v w huv hvw
  rw [eval, eval, eval, h u v w huv hvw]

def ofHom (a : U ⟶ Y) (x : Pair a ⟶ J.X) : Transition a J where
  val u v h := pair a u v h ≫ x
  nat t u v h h' := by
    rw [← Category.assoc]
    congr 1
    apply as_pair <;> simp only [Category.assoc, pair, p₁, p₂, pullback.lift_fst, pullback.lift_snd]

/-- Pull a transition back using any map sending pairs over the same point to pairs
with the same property. -/
def pull (b : V ⟶ W) (f : V ⟶ U)
    (hf : ∀ {Z : Over S} (u v : Z ⟶ V), u ≫ b = v ≫ b → (u ≫ f) ≫ a = (v ≫ f) ≫ a) :
    Transition b J where
  val u v h := r.val (u ≫ f) (v ≫ f) (hf u v h)
  nat t u v h h' := by
    rw [r.nat _ _ _ _ (by rw [Category.assoc t, Category.assoc t, hf u v h])]
    simp only [Category.assoc]

lemma Law.pull (hr : r.Law) (b : V ⟶ W) (f : V ⟶ U) (hf) : (r.pull b f hf).Law :=
  fun _ u v w h k => hr _ _ _ (hf u v h) (hf v w k)

end Transition

/-- A preliminary transition, with its prescribed image and its restriction to the
square-zero closed subscheme already satisfying the cocycle law. -/
structure Problem (D : Param.{u}) (s : Y.left ⟶ Spec D.C) (i : J ⟶ K) (a : U ⟶ Y) where
  e : Transition a J
  image : ∀ ⦃Z : Over S⦄ (u v w : Z ⟶ U) (h : u ≫ a = v ≫ a) (k : v ≫ a = w ≫ a),
    (e.val u v h ≫ i.hom.hom) * (e.val v w k ≫ i.hom.hom) = e.val u w (h.trans k) ≫ i.hom.hom
  red : ∀ ⦃Z : Over S⦄ (u v w : Z ⟶ U) (h : u ≫ a = v ≫ a) (k : v ≫ a = w ≫ a),
    D.Vanishes (w.left ≫ a.left ≫ s) → e.val u v h * e.val v w k = e.val u w (h.trans k)

namespace Problem
open Cover
variable {D : Param.{u}} {s : Y.left ⟶ Spec D.C} {i : J ⟶ K} {a : U ⟶ Y} (L : Problem D s i a)

def Fits (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) (x : Z ⟶ J.X) : Prop :=
  x ≫ i.hom.hom = L.e.val u v h ≫ i.hom.hom ∧
    (D.Vanishes (v.left ≫ a.left ≫ s) → x = L.e.val u v h)

structure Solves (f : V ⟶ U) (r : Transition (f ≫ a) J) : Prop where
  law : r.Law
  fits : ∀ ⦃Z : Over S⦄ (u v : Z ⟶ V) (h : u ≫ f ≫ a = v ≫ f ≫ a)
    (h' : (u ≫ f) ≫ a = (v ≫ f) ≫ a), L.Fits (u ≫ f) (v ≫ f) h' (r.val u v h)

lemma Fits.inv (u v : Z ⟶ U) (h : u ≫ a = v ≫ a) (x : Z ⟶ J.X) (hx : L.Fits u v h x) :
    L.Fits v u h.symm x⁻¹ := by
  constructor
  · rw [GrpObj.inv_comp, hx.1]
    apply inv_eq_of_mul_eq_one_right
    rw [L.image u v u h h.symm]
    exact mul_left_cancel ((L.image u u u rfl rfl).trans (mul_one _).symm)
  · intro ht
    have he : u.left ≫ a.left ≫ s = v.left ≫ a.left ≫ s := by
      simp only [← Category.assoc, ← Over.comp_left, h]
    rw [hx.2 (he ▸ ht)]
    apply inv_eq_of_mul_eq_one_right
    rw [L.red u v u h h.symm ht]
    exact mul_left_cancel ((L.red u u u rfl rfl ht).trans (mul_one _).symm)

variable [Smooth J.X.hom] [Smooth K.X.hom] [IsAffine V.left] [IsAffine W.left]

/-- Solve on a refinement mapping faithfully flatly onto an affine subobject. -/
theorem affine (f : V ⟶ U) (b : V ⟶ W) (j : W ⟶ Y) [Mono j] [Flat b.left]
    [Surjective b.left] (hb : f ≫ a = b ≫ j) : ∃ r, L.Solves f r := by
  have H {Z : Over S} (u v : Z ⟶ V) (h : u ≫ b = v ≫ b) : (u ≫ f) ≫ a = (v ≫ f) ≫ a := by
    rw [Category.assoc, Category.assoc, hb, ← Category.assoc, h, Category.assoc]
  have R {Z : Over S} (v : Z ⟶ V) : (v ≫ f).left ≫ a.left ≫ s = v.left ≫ b.left ≫ j.left ≫ s := by
    rw [Over.comp_left, Category.assoc, ← Category.assoc f.left, ← Over.comp_left, hb,
      Over.comp_left, Category.assoc]
  let r := L.e.pull b f H
  have hi : Cocycle b (r.hom ≫ i.hom.hom) := by
    intro Z u v w h k
    rw [← Category.assoc, ← Category.assoc (pair b v w k), ← Category.assoc (pair b u w _),
      Transition.eval, Transition.eval, Transition.eval]
    exact L.image _ _ _ (H u v h) (H v w k)
  obtain ⟨x, hx, hc, he⟩ := correct b i D (j.left ≫ s) r.hom hi (by
    intro Z u v w h k ht
    rw [Transition.eval, Transition.eval, Transition.eval]
    exact L.red _ _ _ (H u v h) (H v w k) (by rw [R]; exact ht))
  have B {Z : Over S} (u v : Z ⟶ V) (h : u ≫ f ≫ a = v ≫ f ≫ a) : u ≫ b = v ≫ b := by
    apply (cancel_mono j).mp
    rw [Category.assoc, Category.assoc, ← hb, h]
  refine ⟨(Transition.ofHom b x).pull (f ≫ a) (𝟙 V) (fun u v h => by
    rw [Category.comp_id, Category.comp_id, B u v h]), ?_, ?_⟩
  · intro Z u v w h k
    exact hc _ _ _ _ _
  · intro Z u v h h'
    simp only [Transition.pull, Transition.ofHom, Category.comp_id]
    let t := pair b u v (B u v h)
    change L.Fits _ _ _ (t ≫ x)
    constructor
    · rw [Category.assoc, he, ← Category.assoc, Transition.eval]; rfl
    · intro ht
      rw [R] at ht
      have ht' : D.Vanishes (t.left ≫ (base b).left ≫ j.left ≫ s) := by
        have ht₂ : t ≫ p₂ b = v := pullback.lift_snd _ _ _
        rw [← Category.assoc, ← Over.comp_left, ← p₂_base, ← Category.assoc t, ht₂,
          Over.comp_left, Category.assoc]
        exact ht
      rw [hx t ht', Transition.eval]; rfl

end Problem
end Langlands.Ngo.Hitchin.ReductionLifting
