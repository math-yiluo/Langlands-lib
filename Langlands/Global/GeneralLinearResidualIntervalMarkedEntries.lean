import Langlands.Global.GeneralLinearResidualIntervalContourDescent

/-! # Assembling marked values from one list at a time -/
noncomputable section
open scoped Classical
open Finset
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {C V : Type*}
local notation "P" => List (LabelledInterval C)

/-- Recover the list before a singleton move, excluding the moving singleton. -/
def MarkedIntervalList.previous (m : MarkedIntervalList C) : P :=
  ((singletonContourMoveEquiv C).symm m).source.tail

@[simp] theorem previous_markInsertion (c : C) (p : P) (k : Fin (p.length + 1)) :
    (markInsertion c p k).previous = p := by
  rw [MarkedIntervalList.previous, markInsertion, Equiv.symm_apply_apply]
  exact List.take_append_drop _ _

@[simp] theorem MarkedIntervalList.previous_lengthen (m : MarkedIntervalList C) :
    m.lengthen.previous = m.intervals := by
  rw [previous, lengthen, Equiv.symm_apply_apply]
  rfl

theorem MarkedIntervalList.labels_previous (m : MarkedIntervalList C) :
    intervalLabelMultiset m.intervals = m.interval.2 ::ₘ intervalLabelMultiset m.previous := by
  have he := singletonContourMoveEquiv_preserves_labels ((singletonContourMoveEquiv C).symm m)
  rw [Equiv.apply_symm_apply] at he
  rw [he]
  obtain ⟨a, ⟨n, c⟩, b⟩ := m
  cases n <;> simp [previous, singletonContourMoveEquiv, SingletonContourMove.source,
    intervalLabelMultiset]

theorem previous_mem_intervalLists {c : C} {w : Multiset C} {q : P}
    (hq : q ∈ intervalLists (c ::ₘ w)) {i : Fin q.length} (hi : i ∈ intervalPositions c q) :
    (markInterval q i).previous ∈ intervalLists w := by
  have he := (markInterval q i).labels_previous
  rw [markInterval_intervals, mem_intervalLists.mp hq,
    show (markInterval q i).interval.2 = c from mem_intervalPositions.mp hi,
    ← Multiset.singleton_add, ← Multiset.singleton_add] at he
  exact mem_intervalLists.mpr (add_left_cancel he.symm)

theorem MarkedIntervalList.lengthen_injective :
    Function.Injective (MarkedIntervalList.lengthen (C := C)) := by
  intro m n h
  exact SingletonContourMove.joinSingleton.inj ((singletonContourMoveEquiv C).injective h)

/-- On the outputs from `p`, assign each lengthened mark its individual jump
and each insertion the common stationary value. Values outside these outputs
are immaterial and default to the stationary value. -/
def intervalMoveEntries (c : C) (p : P) (base : V) (J : ↥(intervalPositions c p) → V) :
    MarkedIntervalList C → V :=
  Function.extend (fun i : ↥(intervalPositions c p) => (markInterval p i.val).lengthen) J
    (fun _ => base)

variable {c : C} {p : List (LabelledInterval C)} {base v : V} {J : ↥(intervalPositions c p) → V}

theorem intervalMoveEntries_insert (k : Fin (p.length + 1)) :
    intervalMoveEntries c p base J (markInsertion c p k) = base := by
  apply Function.extend_apply'
  rintro ⟨i, hi⟩
  have h := (singletonContourMoveEquiv C).injective
    (show singletonContourMoveEquiv C (.joinSingleton (markInterval p i.val)) =
      singletonContourMoveEquiv C (.insertSingleton c (p.take k.val) (p.drop k.val)) from hi)
  contradiction

theorem intervalMoveEntries_join (i : ↥(intervalPositions c p)) :
    intervalMoveEntries c p base J (markInterval p i.val).lengthen = J i := by
  have hi : Function.Injective (fun i : ↥(intervalPositions c p) => (markInterval p i.val).lengthen) := by
    intro a b h
    apply Subtype.ext
    have ha := congrArg (fun m => m.before.length) (MarkedIntervalList.lengthen_injective h)
    apply Fin.ext
    simpa only [markInterval, List.length_take, min_eq_left a.val.isLt.le,
      min_eq_left b.val.isLt.le] using ha
  exact hi.extend_apply J (fun _ => base) i

variable [AddCommGroup V]

theorem isIntervalMove_entries (hv : v = base + ∑ i, J i) :
    IsIntervalMove c p v (intervalMoveEntries c p base J) := by
  refine ⟨base, fun k => intervalMoveEntries_insert k, hv.trans ?_⟩
  rw [← Finset.sum_attach (intervalPositions c p)]
  congr 1
  exact Fintype.sum_congr _ _ (fun i => (intervalMoveEntries_join i).symm)

/-- Local marked formulas need only agree with the entry for their own source
list. The inverse move selects that list in each destination sum. -/
theorem HasIntervalStep.of_previous {w : Multiset C} {T U : List (LabelledInterval C) → V}
    (I : List (LabelledInterval C) → MarkedIntervalList C → V)
    (h : ∀ p ∈ intervalLists w, IsIntervalMove c p (T p) (I p))
    (hs : ∀ q ∈ intervalLists (c ::ₘ w), U q =
      ∑ i ∈ intervalPositions c q, I (markInterval q i).previous (markInterval q i)) :
    HasIntervalStep c w T U := by
  refine ⟨fun m => I m.previous m, ?_, hs⟩
  intro p hp
  obtain ⟨b, hb, he⟩ := h p hp
  refine ⟨b, fun k => ?_, ?_⟩
  · simp only [previous_markInsertion, hb]
  · simpa only [MarkedIntervalList.previous_lengthen, markInterval_intervals] using he

end Langlands.Global.GeneralLinearResidual
