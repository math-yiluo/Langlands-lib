import Langlands.Ngo.Counting.CoarseTwists
import Mathlib.CategoryTheory.Bicategory.Grothendieck
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete

/-! # Transporters for a weak action with Frobenius -/

open CategoryTheory CategoryTheory.Endofunctor Langlands.GroupoidCardinality
open scoped CategoryTheory.Bicategory

namespace Langlands.Ngo.Counting

universe u v r t w

set_option backward.isDefEq.respectTransparency false in
/-- Relabel the arrows of the Grothendieck construction after a change of base. -/
def transportLabels {B D : Type u} [Category.{v} B] [Category.{v} D] (J : B ⥤ D)
    (A : LocallyDiscrete D ⥤ᵖ Cat.{r,t}) :
    Pseudofunctor.Grothendieck (J.toPseudofunctor.comp A) ⥤ Pseudofunctor.Grothendieck A where
  obj x := ⟨J.obj x.base, x.fiber⟩
  map f := ⟨J.map f.base, f.fiber⟩
  map_id x := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (J.map_id x.base) ?_
    simp [PrelaxFunctor.map₂_eqToHom]
    rfl
  map_comp f g := by
    refine Pseudofunctor.Grothendieck.Hom.ext _ _ (J.map_comp f.base g.base) ?_
    simp [Quiver.Hom.toLoc, PrelaxFunctor.map₂_eqToHom]
    rfl

-- The hom and object universes of the category acted on can vary independently.
set_option linter.checkUnivs false in
/-- A weak left action on a category, with composition in the one-object
category given by multiplication in reverse order. -/
abbrev WeakAction (P : Type u) [Group P] := LocallyDiscrete (SingleObj P) ⥤ᵖ Cat.{r,t}

namespace WeakAction

variable {P : Type u} [Group P] (A : WeakAction.{u,r,t} P)

/-- The category acted on. -/
abbrev Fiber := A.obj (.mk (SingleObj.star P))

/-- The functor of translation by a group element. -/
abbrev translate (p : P) : A.Fiber ⥤ A.Fiber :=
  (A.map (show SingleObj.star P ⟶ SingleObj.star P from p).toLoc).toFunctor

/-- Objects of the fibre with arrows given by a label and an inner morphism. -/
abbrev Transporter := Pseudofunctor.Grothendieck A

variable (σ : P ≃* P)

/-- Equivariance up to coherent isomorphism relative to `σ`. -/
abbrev Equivariant := Pseudofunctor.StrongTrans A
  (σ.toMonoidHom.toFunctor.toPseudofunctor.comp A)

/-- Frobenius on transporters, acting by `σ` on their labels. -/
def frobenius (F : A.Equivariant σ) : A.Transporter ⥤ A.Transporter :=
  Pseudofunctor.Grothendieck.map F ⋙ transportLabels σ.toMonoidHom.toFunctor A

/-- The Frobenius functor on the fibre. -/
abbrev onFiber (F : A.Equivariant σ) : A.Fiber ⥤ A.Fiber :=
  (F.app (.mk (SingleObj.star P))).toFunctor

/-- Weight by the character of the label of the structure isomorphism. -/
def weight (F : A.Equivariant σ) {K : Type w} [Field K]
    (χ : P →* Kˣ) (hχ : ∀ h, χ (σ h) = χ h) : Weight (IsoAlgebra (A.frobenius σ F)) K where
  val x := χ x.obj.str.base
  invariant {x y} f := by
    have h : (y.obj.str.base : P) * σ f.hom.f.base = f.hom.f.base * x.obj.str.base :=
      congrArg (fun g => g.base) f.hom.h
    rw [← mul_inv_eq_iff_eq_mul.mpr h.symm, map_mul, map_mul, map_inv, hχ,
      mul_comm (χ f.hom.f.base), mul_assoc, mul_inv_cancel, mul_one]

end WeakAction

/-- A geometric action on a groupoid with finite automorphisms can be
replaced by its action on classes in the twisted mass. -/
def TransporterMassStatement : Prop :=
  ∀ (P : Type u) [Group P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
    (A : WeakAction.{u,r,t} P) [IsGroupoid A.Fiber] (F : A.Equivariant σ)
    (c : A.Fiber → M), Function.Surjective c →
    (∀ x y, c x = c y ↔ Nonempty (x ≅ y)) →
    (∀ p x, c ((A.translate p).obj x) = p • c x) →
    (∀ x, c ((A.onFiber σ F).obj x) = τ (c x)) →
    (∀ x : A.Fiber, Finite (x ⟶ x)) →
    IsGroupoid A.Transporter ∧
      ∀ (h : IsFinite (TwistedGroupoid σ τ he)),
        ∃ h' : IsFinite (IsoAlgebra (A.frobenius σ F)),
          ∀ (K : Type w) [Field K] [CharZero K] (χ : P →* Kˣ) (hχ : ∀ p, χ (σ p) = χ p),
            weightedCard h' (A.weight σ F χ hχ) = weightedCard h (twistWeight σ τ he χ hχ)

end Langlands.Ngo.Counting
