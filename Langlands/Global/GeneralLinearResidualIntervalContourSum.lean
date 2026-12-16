import Langlands.Global.GeneralLinearResidualContourDescentWeights
import Mathlib.Data.Set.Finite.List
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Multiset.FinsetOps

/-! # Finite sums of labelled singleton contour moves -/
noncomputable section
open scoped Classical
open Finset
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {C V : Type*} [AddCommMonoid V]
local notation "P" => List (LabelledInterval C)

theorem length_le_intervalLabelMultiset_card (p : P) : p.length ≤ (intervalLabelMultiset p).card := by
  induction p with
  | nil => exact Nat.zero_le _
  | cons a p ih =>
    simp only [List.length_cons, intervalLabelMultiset, Multiset.card_add, Multiset.card_replicate]
    omega

theorem mem_intervalLabelMultiset_bounds (p : P) (a : LabelledInterval C) (ha : a ∈ p) :
    a.1 < (intervalLabelMultiset p).card ∧ a.2 ∈ intervalLabelMultiset p := by
  induction p with
  | nil => simp at ha
  | cons b p ih =>
    simp only [intervalLabelMultiset, Multiset.card_add, Multiset.card_replicate, Multiset.mem_add]
    rcases List.mem_cons.mp ha with rfl | ha
    · exact ⟨by omega, Or.inl (by simp)⟩
    exact ⟨(ih ha).1.trans_le (Nat.le_add_left _ _), Or.inr (ih ha).2⟩

theorem finite_intervalLabelMultiset (w : Multiset C) : {p : P | intervalLabelMultiset p = w}.Finite := by
  let T := range w.card ×ˢ w.toFinset
  refine ((List.finite_length_le (↥T) w.card).image (List.map Subtype.val)).subset ?_
  rintro p (hp : intervalLabelMultiset p = w)
  have hm (a : {i // i ∈ p}) : a.val ∈ T := by
    have hb := mem_intervalLabelMultiset_bounds p a a.property
    rw [hp] at hb
    exact mem_product.mpr ⟨mem_range.mpr hb.1, Multiset.mem_toFinset.mpr hb.2⟩
  refine ⟨p.attach.map (fun a => ⟨a.val, hm a⟩), ?_, ?_⟩
  · change (List.map _ _).length ≤ w.card
    rw [List.length_map, List.length_attach, ← hp]
    exact length_le_intervalLabelMultiset_card p
  · rw [List.map_map]
    exact List.attach_map_val.trans p.map_id

/-- All ordered interval lists with the given expanded multiset. -/
def intervalLists (w : Multiset C) : Finset P := (finite_intervalLabelMultiset w).toFinset

@[simp] theorem mem_intervalLists {p : P} {w : Multiset C} : p ∈ intervalLists w ↔ intervalLabelMultiset p = w :=
  Set.Finite.mem_toFinset _

@[simp] theorem intervalLists_zero : intervalLists (0 : Multiset C) = {[]} := by
  ext p
  rw [mem_intervalLists, mem_singleton]
  constructor
  · intro h
    have hle := length_le_intervalLabelMultiset_card p
    rw [h, Multiset.card_zero] at hle
    exact List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hle)
  · rintro rfl
    rfl

/-- Positions of all intervals with a prescribed label, counting repeats. -/
def intervalPositions (c : C) (p : P) : Finset (Fin p.length) :=
  univ.filter fun k => (p.get k).2 = c

@[simp] theorem mem_intervalPositions {c : C} {p : P} {k : Fin p.length} :
    k ∈ intervalPositions c p ↔ (p.get k).2 = c := by simp [intervalPositions]

/-- Mark an interval by its position, retaining the two adjacent lists. -/
def markInterval (p : P) (k : Fin p.length) : MarkedIntervalList C :=
  ⟨p.take k, p.get k, p.drop (k + 1)⟩

@[simp] theorem markInterval_intervals (p : P) (k : Fin p.length) :
    (markInterval p k).intervals = p := by
  simp only [MarkedIntervalList.intervals, markInterval, List.get_eq_getElem]
  rw [← List.drop_eq_getElem_cons k.isLt, List.take_append_drop]

/-- Marking a singleton inserted in a gap. -/
def markInsertion (c : C) (p : P) (k : Fin (p.length + 1)) : MarkedIntervalList C :=
  singletonContourMoveEquiv C (.insertSingleton c (p.take k) (p.drop k))

/-- Marking the lengthened interval in a residue term. -/
def MarkedIntervalList.lengthen (m : MarkedIntervalList C) : MarkedIntervalList C :=
  singletonContourMoveEquiv C (.joinSingleton m)

@[simp] theorem markInsertion_length (c : C) (p : P) (k : Fin (p.length + 1)) :
    (markInsertion c p k).intervals.length = p.length + 1 := by
  simp only [markInsertion, singletonContourMoveEquiv, Equiv.coe_fn_mk, MarkedIntervalList.intervals,
    List.length_append, List.length_cons, List.length_take, List.length_drop]
  omega

@[simp] theorem MarkedIntervalList.lengthen_length (m : MarkedIntervalList C) :
    m.lengthen.intervals.length = m.intervals.length := by
  simp [lengthen, singletonContourMoveEquiv, MarkedIntervalList.intervals]

@[simp] theorem markInsertion_labels (c : C) (p : P) (k : Fin (p.length + 1)) :
    intervalLabelMultiset (markInsertion c p k).intervals = c ::ₘ intervalLabelMultiset p := by
  unfold markInsertion
  rw [singletonContourMoveEquiv_preserves_labels]
  simp [SingletonContourMove.source, intervalLabelMultiset]

@[simp] theorem MarkedIntervalList.lengthen_labels (m : MarkedIntervalList C) :
    intervalLabelMultiset m.lengthen.intervals = m.interval.2 ::ₘ intervalLabelMultiset m.intervals := by
  unfold lengthen
  rw [singletonContourMoveEquiv_preserves_labels]
  simp [SingletonContourMove.source, intervalLabelMultiset]

theorem markInterval_injective :
    Function.Injective (fun z : Σ p : P, Fin p.length => markInterval z.1 z.2) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ (h : markInterval p i = markInterval q j)
  have he : p = q := by simpa using congrArg MarkedIntervalList.intervals h
  subst q
  have hi : i = j := Fin.ext (by
    simpa only [markInterval, List.length_take, min_eq_left i.isLt.le, min_eq_left j.isLt.le] using
      congrArg (fun m => m.before.length) h)
  subst j
  rfl

theorem markInsertion_injective (c : C) :
    Function.Injective (fun z : Σ p : P, Fin (p.length + 1) => markInsertion c z.1 z.2) := by
  rintro ⟨p, i⟩ ⟨q, j⟩ (h : markInsertion c p i = markInsertion c q j)
  have he : p = q := by
    simpa [markInsertion, singletonContourMoveEquiv] using congrArg (fun m => m.before ++ m.after) h
  subst q
  have hi : i = j := Fin.ext (by
    have hi' : i.val ≤ p.length := by omega
    have hj' : j.val ≤ p.length := by omega
    simpa [markInsertion, singletonContourMoveEquiv, min_eq_left hi', min_eq_left hj'] using
      congrArg (fun m => m.before.length) h)
  subst j
  rfl

/-- The interval lists for `w` with one occurrence of the label `c` marked. -/
def intervalMarks (c : C) (w : Multiset C) : Finset (MarkedIntervalList C) :=
  ((intervalLists w).sigma (intervalPositions c)).image fun z => markInterval z.1 z.2

@[simp] theorem mem_intervalMarks {c : C} {w : Multiset C} {m : MarkedIntervalList C} :
    m ∈ intervalMarks c w ↔ intervalLabelMultiset m.intervals = w ∧ m.interval.2 = c := by
  constructor
  · intro h
    obtain ⟨⟨p, i⟩, hi, rfl⟩ := mem_image.mp h
    obtain ⟨hp, hi⟩ := mem_sigma.mp hi
    exact ⟨by simpa using mem_intervalLists.mp hp, mem_intervalPositions.mp hi⟩
  · rintro ⟨hw, hc⟩
    obtain ⟨b, a, d⟩ := m
    let i : Fin (b ++ a :: d).length := ⟨b.length, by simp⟩
    have h : markInterval (b ++ a :: d) i = ⟨b, a, d⟩ := by
      simp [markInterval, i]
    refine mem_image.mpr ⟨⟨b ++ a :: d, i⟩, mem_sigma.mpr ⟨mem_intervalLists.mpr hw, ?_⟩, h⟩
    apply mem_intervalPositions.mpr
    exact (congrArg (fun m => m.interval.2) h).trans hc

theorem sum_intervalMarks (c : C) (w : Multiset C) (I : MarkedIntervalList C → V) :
    ∑ m ∈ intervalMarks c w, I m =
      ∑ p ∈ intervalLists w, ∑ i ∈ intervalPositions c p, I (markInterval p i) := by
  rw [intervalMarks, sum_image markInterval_injective.injOn, sum_sigma]

theorem sum_markInsertion (c : C) (w : Multiset C) (I : MarkedIntervalList C → V) :
    ∑ p ∈ intervalLists w, ∑ i, I (markInsertion c p i) =
      ∑ m ∈ (intervalMarks c (c ::ₘ w)).filter (fun m => m.interval.1 = 0), I m := by
  rw [sum_sigma']
  refine sum_bij (fun z _ => markInsertion c z.1 z.2) ?_
    (fun _ _ _ _ he => markInsertion_injective c he) ?_ (fun _ _ => rfl)
  · rintro ⟨p, i⟩ hi
    have hp := mem_intervalLists.mp (mem_sigma.mp hi).1
    refine mem_filter.mpr ⟨mem_intervalMarks.mpr ⟨?_, rfl⟩, rfl⟩
    exact (markInsertion_labels c p i).trans (congrArg (Multiset.cons c) hp)
  · rintro ⟨b, ⟨n, a⟩, d⟩ hm
    obtain ⟨h, hn⟩ := mem_filter.mp hm
    obtain ⟨hw, ha⟩ := mem_intervalMarks.mp h
    change n = 0 at hn
    change a = c at ha
    subst n a
    let i : Fin ((b ++ d).length + 1) := ⟨b.length, by simp⟩
    have he : markInsertion c (b ++ d) i = ⟨b, (0, c), d⟩ := by
      simp [markInsertion, singletonContourMoveEquiv, i]
    rw [← he, markInsertion_labels, ← Multiset.singleton_add, ← Multiset.singleton_add] at hw
    exact ⟨⟨b ++ d, i⟩, mem_sigma.mpr ⟨mem_intervalLists.mpr (add_left_cancel hw),
      mem_univ _⟩, he⟩

theorem sum_markLengthen (c : C) (w : Multiset C) (I : MarkedIntervalList C → V) :
    ∑ m ∈ intervalMarks c w, I m.lengthen =
      ∑ m ∈ (intervalMarks c (c ::ₘ w)).filter (fun m => ¬m.interval.1 = 0), I m := by
  refine sum_bij (fun m _ => m.lengthen) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro m hm
    obtain ⟨hw, hc⟩ := mem_intervalMarks.mp hm
    exact mem_filter.mpr ⟨mem_intervalMarks.mpr ⟨by rw [m.lengthen_labels, hc, hw], hc⟩,
      Nat.succ_ne_zero _⟩
  · intro m _ n _ he
    exact SingletonContourMove.joinSingleton.inj ((singletonContourMoveEquiv C).injective he)
  · rintro ⟨b, ⟨n, a⟩, d⟩ hm
    obtain ⟨h, hn⟩ := mem_filter.mp hm
    obtain ⟨hw, ha⟩ := mem_intervalMarks.mp h
    change n ≠ 0 at hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    let m : MarkedIntervalList C := ⟨b, (k, a), d⟩
    change intervalLabelMultiset m.lengthen.intervals = _ at hw
    change m.interval.2 = c at ha
    rw [m.lengthen_labels, ha, ← Multiset.singleton_add, ← Multiset.singleton_add] at hw
    exact ⟨m, mem_intervalMarks.mpr ⟨add_left_cancel hw, ha⟩, rfl⟩

/-- The marked terms at the next level come from stationary insertions and
residue joins, with each occurrence counted once. -/
theorem sum_insert_join_intervalLists (c : C) (w : Multiset C) (I : MarkedIntervalList C → V) :
    ∑ p ∈ intervalLists w, ((∑ i, I (markInsertion c p i)) +
      ∑ i ∈ intervalPositions c p, I (markInterval p i).lengthen) =
    ∑ q ∈ intervalLists (c ::ₘ w), ∑ i ∈ intervalPositions c q, I (markInterval q i) := by
  rw [sum_add_distrib, sum_markInsertion, ← sum_intervalMarks c w (fun m => I m.lengthen),
    sum_markLengthen, sum_filter_add_sum_filter_not, sum_intervalMarks]

end Langlands.Global.GeneralLinearResidual
