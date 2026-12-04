import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.Order.Group.Multiset
import Mathlib.Logic.Equiv.Basic

/-! # Indexing the two branches of a singleton contour move -/

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

/-- An interval with a label for its common inducing representation. Its length
is one more than the first coordinate. -/
abbrev LabelledInterval (C : Type*) := ℕ × C

/-- A list of intervals with a specified interval occurring in the list. -/
structure MarkedIntervalList (C : Type*) where
  before : List (LabelledInterval C)
  interval : LabelledInterval C
  after : List (LabelledInterval C)

/-- The interval list obtained by reinserting its marked interval. -/
def MarkedIntervalList.intervals {C : Type*} (p : MarkedIntervalList C) : List (LabelledInterval C) :=
  p.before ++ p.interval :: p.after

/-- The stationary term moves the singleton into the indicated gap. A residue
term appends the singleton to the marked interval with its own label. -/
inductive SingletonContourMove (C : Type*)
  | insertSingleton (label : C) (before after : List (LabelledInterval C))
  | joinSingleton (p : MarkedIntervalList C)

/-- Before the move the singleton is the first of the intervals under
consideration. For a join it has the label of the marked interval. -/
def SingletonContourMove.source {C : Type*} : SingletonContourMove C → List (LabelledInterval C)
  | .insertSingleton c b a => (0, c) :: (b ++ a)
  | .joinSingleton p => (0, p.interval.2) :: p.intervals

/-- The two branches give exactly the lists with a marked interval. A marked
singleton comes from insertion. A longer marked interval is split by shortening
it by one, and that singleton is joined into it by the residue branch. -/
def singletonContourMoveEquiv (C : Type*) : SingletonContourMove C ≃ MarkedIntervalList C where
  toFun := fun
    | .insertSingleton c b a => ⟨b, (0, c), a⟩
    | .joinSingleton p => ⟨p.before, (p.interval.1 + 1, p.interval.2), p.after⟩
  invFun := fun
    | ⟨b, (0, c), a⟩ => .insertSingleton c b a
    | ⟨b, (n + 1, c), a⟩ => .joinSingleton ⟨b, (n, c), a⟩
  left_inv := by
    rintro (⟨c, b, a⟩ | ⟨b, ⟨n, c⟩, a⟩) <;> rfl
  right_inv := by
    rintro ⟨b, ⟨n, c⟩, a⟩
    cases n <;> rfl

/-- Expand each labelled interval to one copy of its label for each position. -/
def intervalLabelMultiset {C : Type*} : List (LabelledInterval C) → Multiset C
  | [] => 0
  | a :: as => Multiset.replicate (a.1 + 1) a.2 + intervalLabelMultiset as

@[simp]
theorem intervalLabelMultiset_append {C : Type*} (a b : List (LabelledInterval C)) :
    intervalLabelMultiset (a ++ b) = intervalLabelMultiset a + intervalLabelMultiset b := by
  induction a with
  | nil => simp [intervalLabelMultiset]
  | cons i a ih => simp [intervalLabelMultiset, ih, add_assoc]

/-- The interval evolution keeps the exact multiset of inducing labels. -/
theorem singletonContourMoveEquiv_preserves_labels {C : Type*} (p : SingletonContourMove C) :
    intervalLabelMultiset ((singletonContourMoveEquiv C p).intervals) = intervalLabelMultiset p.source := by
  rcases p with ⟨c, b, a⟩ | ⟨b, ⟨n, c⟩, a⟩ <;>
    simp [singletonContourMoveEquiv, MarkedIntervalList.intervals, SingletonContourMove.source,
      intervalLabelMultiset, ← Multiset.singleton_add, add_assoc, add_comm, add_left_comm]

/-- The bijection on contour terms for a fixed multiset of inducing labels. -/
def singletonContourMoveEquivForLabels {C : Type*} (w : Multiset C) :
    {p : SingletonContourMove C // intervalLabelMultiset p.source = w} ≃
      {p : MarkedIntervalList C // intervalLabelMultiset p.intervals = w} :=
  (singletonContourMoveEquiv C).subtypeEquiv fun p => by
    rw [singletonContourMoveEquiv_preserves_labels]

end Langlands.Global.GeneralLinearResidual
