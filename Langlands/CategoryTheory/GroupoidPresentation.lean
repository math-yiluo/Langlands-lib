import Langlands.CategoryTheory.GroupoidCardinality

/-! # Weighted cardinality from a finite family meeting all isomorphism classes -/

open CategoryTheory

namespace Langlands.GroupoidCardinality

universe v u t w w'

/-- Apply a function to each value of an invariant weight. -/
def Weight.map {C : Type u} [Category.{v} C] {K : Type w} {L : Type w'}
    (a : Weight C K) (f : K → L) : Weight C L where
  val x := f (a.val x)
  invariant g := congrArg f (a.invariant g)

/-- All arrows from the given object into an indexed family, with target index retained. -/
abbrev ArrowsTo {C : Type u} [Category.{v} C] {I : Type t} (r : I → C) (x : C) :=
  Σ i : I, x ⟶ r i

/-- Count on a family with possible repetitions and change coefficient fields. -/
def PresentationStatement : Prop :=
  (∀ (C : Type u) [Category.{v} C] [IsGroupoid C] (I : Type t) [Fintype I] (r : I → C),
    (∀ x : C, ∃ i, Nonempty (x ≅ r i)) → (∀ i, Finite (ArrowsTo r (r i))) →
    ∃ h : IsFinite C, ∀ (K : Type w) [Field K] [CharZero K] (a : Weight C K),
      weightedCard h a = ∑ i, a.val (r i) / (Nat.card (ArrowsTo r (r i)) : K)) ∧
  (∀ (C : Type u) [Category.{v} C] (h : IsFinite C)
    (K : Type w) [Field K] (L : Type w') [Field L] (f : K →+* L) (a : Weight C K),
    f (weightedCard h a) = weightedCard h (a.map f))

end Langlands.GroupoidCardinality
