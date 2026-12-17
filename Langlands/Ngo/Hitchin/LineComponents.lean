import Langlands.Ngo.Hitchin.PicardComponents
import Langlands.AlgebraicGeometry.Picard.Functor
import Mathlib.GroupTheory.Congruence.Hom

/-! # Line bundle classes modulo connected families -/

noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard

namespace Langlands.Ngo.Hitchin

variable {k : Type u} [Field k] (Y : Over (Spec (.of k))) {S : Over (Spec (.of k))}
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))
local notation "Pic" => Langlands.AlgebraicGeometry.Picard.Group

/-- The two restrictions of one Picard class over a connected parameter scheme. -/
inductive LineStep : Pic Y.left → Pic Y.left → Prop
  | family {S : Over (Spec (.of k))} [ConnectedSpace S.left]
      (s t : pt ⟶ S) (L : Pic (Hitchin.family Y S).left) :
      LineStep (Group.pullback (parameterFiber Y s).left L)
        (Group.pullback (parameterFiber Y t).left L)

lemma LineStep.add_right {a b : Pic Y.left} (h : LineStep Y a b) (c : Pic Y.left) :
    LineStep Y (a + c) (b + c) := by
  cases h with
  | @family S _ s t L =>
    have hc (u : pt ⟶ S) : Group.pullback (parameterFiber Y u).left
        (Group.pullback (Hitchin.family Y S).hom c) = c := by
      rw [← AddMonoidHom.comp_apply, ← Group.pullback_comp, Over.w]
      exact DFunLike.congr_fun (Group.pullback_id Y.left) c
    simpa only [map_add, hc] using
      LineStep.family (Y := Y) s t (L + Group.pullback (Hitchin.family Y S).hom c)

private lemma lineChain_add {a b : Pic Y.left} (h : Relation.EqvGen (LineStep Y) a b)
    (c : Pic Y.left) : Relation.EqvGen (LineStep Y) (a + c) (b + c) := by
  induction h with
  | rel _ _ p => exact .rel _ _ (LineStep.add_right Y p c)
  | refl => exact .refl _
  | symm _ _ _ ih => exact .symm _ _ ih
  | trans _ _ _ _ _ ih ik => exact .trans _ _ _ ih ik

/-- Chains of connected families form a congruence for tensor product. -/
def lineCongruence : AddCon (Pic Y.left) where
  toSetoid := Relation.EqvGen.setoid (LineStep Y)
  add' {a b c d} h i := by
    refine Relation.EqvGen.trans _ _ _ (lineChain_add Y h c) ?_
    rw [add_comm b c, add_comm b d]
    exact lineChain_add Y i b

/-- The group of line bundle classes modulo chains of connected families. -/
abbrev lineComponents := (lineCongruence Y).Quotient

/-- The component homomorphism on the ordinary Picard group. -/
def lineClass : Pic Y.left →+ lineComponents Y := (lineCongruence Y).mk'

theorem lineClass_surjective : Function.Surjective (lineClass Y) :=
  (lineCongruence Y).mk'_surjective

theorem lineClass_eq_iff (a b : Pic Y.left) :
    lineClass Y a = lineClass Y b ↔ Relation.EqvGen (LineStep Y) a b :=
  (lineCongruence Y).eq

theorem lineClass_family [ConnectedSpace S.left] (s t : pt ⟶ S) (L : Pic (family Y S).left) :
    lineClass Y (Group.pullback (parameterFiber Y s).left L) =
      lineClass Y (Group.pullback (parameterFiber Y t).left L) :=
  (lineClass_eq_iff Y _ _).mpr (.rel _ _ (.family s t L))

variable {A : Type v} [AddCommGroup A] (f : Pic Y.left →+ A)

/-- Descend an additive invariant constant in connected families. -/
def lineComponentsLift (h : ∀ a b, LineStep Y a b → f a = f b) : lineComponents Y →+ A :=
  (lineCongruence Y).lift f (by
    intro a b e
    change f a = f b
    change Relation.EqvGen (LineStep Y) a b at e
    induction e with
    | rel _ _ p => exact h _ _ p
    | refl => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ik => exact ih.trans ik)

theorem lineComponentsLift_class (h : ∀ a b, LineStep Y a b → f a = f b) (a : Pic Y.left) :
    lineComponentsLift Y f h (lineClass Y a) = f a := rfl

/-- A surjective invariant separating precisely the components identifies the quotient. -/
def lineComponentsEquivOfSurjective (hs : Function.Surjective f)
    (he : ∀ a b, f a = f b ↔ lineClass Y a = lineClass Y b) : lineComponents Y ≃+ A :=
  AddEquiv.ofBijective (lineComponentsLift Y f (fun a b h =>
    (he a b).mpr ((lineClass_eq_iff Y a b).mpr (.rel _ _ h)))) (by
    constructor
    · intro x y
      obtain ⟨a, rfl⟩ := lineClass_surjective Y x
      obtain ⟨b, rfl⟩ := lineClass_surjective Y y
      exact (he a b).mp
    · intro x
      obtain ⟨a, rfl⟩ := hs x
      exact ⟨lineClass Y a, rfl⟩)

theorem lineComponentsEquivOfSurjective_class (hs : Function.Surjective f)
    (he : ∀ a b, f a = f b ↔ lineClass Y a = lineClass Y b) (a : Pic Y.left) :
    lineComponentsEquivOfSurjective Y f hs he (lineClass Y a) = f a := rfl

end Langlands.Ngo.Hitchin
