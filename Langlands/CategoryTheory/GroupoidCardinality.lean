import Mathlib.CategoryTheory.Action
import Mathlib.CategoryTheory.Skeletal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Field.Defs

/-! # Weighted cardinality of finite groupoids

An essentially finite groupoid can have infinitely many objects. We sum over its
skeleton, retaining the full automorphism group at each representative.
-/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe v v' u u' w

/-- Finiteness in the sense of Ngô §8.1.3. All endomorphisms are automorphisms. -/
structure IsFinite (C : Type u) [Category.{v} C] : Prop where
  groupoid : IsGroupoid C
  classes : Finite (Skeleton C)
  automorphisms : ∀ x : C, Finite (x ⟶ x)

/-- An object weight constant along arrows. -/
structure Weight (C : Type u) [Category.{v} C] (K : Type w) where
  val : C → K
  invariant : ∀ {x y : C}, (x ⟶ y) → val x = val y

variable {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D] {K : Type w}

/-- Pull back a weight along a functor. -/
def Weight.pullback (b : Weight D K) (F : C ⥤ D) : Weight C K where
  val x := b.val (F.obj x)
  invariant f := b.invariant (F.map f)

/-- External product of two weights. -/
def Weight.prod [Mul K] (a : Weight C K) (b : Weight D K) : Weight (C × D) K where
  val x := a.val x.1 * b.val x.2
  invariant f := congrArg₂ (· * ·) (a.invariant f.1) (b.invariant f.2)

/-- Sum a weight over isomorphism classes divided by automorphism orders. -/
noncomputable def weightedCard [Field K] (h : IsFinite C) (a : Weight C K) : K :=
  letI := h.classes
  letI := Fintype.ofFinite (Skeleton C)
  ∑ s : Skeleton C, let x := (fromSkeleton C).obj s
                    a.val x / (Nat.card (x ⟶ x) : K)

/-- Transport under equivalence, multiplication under product, and the finite action formula. -/
def BasicStatement : Prop :=
  (∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
      (e : C ≌ D) (h' : IsFinite D),
      ∃ h : IsFinite C, ∀ (K : Type w) [Field K] [CharZero K] (a : Weight D K),
        weightedCard h (a.pullback e.functor) = weightedCard h' a) ∧
  (∀ (C : Type u) [Category.{v} C] (D : Type u') [Category.{v'} D]
      (h : IsFinite C) (h' : IsFinite D),
      ∃ hp : IsFinite (C × D), ∀ (K : Type w) [Field K] [CharZero K]
        (a : Weight C K) (b : Weight D K),
        weightedCard hp (a.prod b) = weightedCard h a * weightedCard h' b) ∧
  (∀ (G : Type v) [Group G] [Finite G] (X : Type u) [Fintype X] [MulAction G X],
      ∃ h : IsFinite (ActionCategory G X), ∀ (K : Type w) [Field K] [CharZero K]
        (a : Weight (ActionCategory G X) K),
        weightedCard h a = (∑ x : X, a.val (ActionCategory.objEquiv G X x)) / (Nat.card G : K))

end Langlands.GroupoidCardinality
