import Langlands.Global.GeneralLinearResidualIntervalContourSum
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.List.OfFn

/-! # Factorial averaging and descending through the singleton contours -/
noncomputable section
open Finset
set_option autoImplicit false
namespace Langlands.Global.GeneralLinearResidual
variable {C V : Type*} [AddCommGroup V] [Module ℂ V]
local notation "P" => List (LabelledInterval C)

/-- Average over orders of the nondistinguished intervals. All other
normalizing constants are included in the summands. -/
def intervalAverage (w : Multiset C) (T : P → V) : V :=
  ∑ p ∈ intervalLists w, (p.length.factorial : ℂ)⁻¹ • T p

/-- In the shift of one summand the stationary entry can be assigned any
insertion position. Each jump gives the marked term on a longer interval. -/
def IsIntervalMove (c : C) (p : P) (v : V) (I : MarkedIntervalList C → V) : Prop :=
  ∃ base : V, (∀ k, I (markInsertion c p k) = base) ∧
    v = base + ∑ i ∈ intervalPositions c p, I (markInterval p i).lengthen

/-- At a fixed new list, the partial sums corresponding to the marked
positions reassemble the new contour entry. -/
def HasIntervalStep (c : C) (w : Multiset C) (T U : P → V) : Prop :=
  ∃ I : MarkedIntervalList C → V,
    (∀ p ∈ intervalLists w, IsIntervalMove c p (T p) I) ∧
    ∀ q ∈ intervalLists (c ::ₘ w), U q = ∑ i ∈ intervalPositions c q, I (markInterval q i)

variable {c : C} {w : Multiset C} {p : List (LabelledInterval C)} {v : V}
    {I : MarkedIntervalList C → V} {T U : List (LabelledInterval C) → V}

omit [Module ℂ V] in
theorem IsIntervalMove.of_sum {ι : Type*} (s : Finset ι) (e : ι → V) (F : ι → MarkedIntervalList C → V)
    (h : ∀ i ∈ s, IsIntervalMove c p (e i) (F i)) :
    IsIntervalMove c p (∑ i ∈ s, e i) (fun m => ∑ i ∈ s, F i m) := by
  classical
  choose! B hB he using h
  refine ⟨∑ i ∈ s, B i, fun k => sum_congr rfl fun i hi => hB i hi k, ?_⟩
  rw [sum_congr rfl he, sum_add_distrib, sum_comm (s := s)]

/-- Absorb the ratio of the joined and original contour constants into
the two entries. This leaves just the factorials for `intervalAverage`. -/
theorem IsIntervalMove.of_ratio (a : ℂ) (ha : a ≠ 0) (a' : P → ℂ) (base : V)
    (hins : ∀ k, a' (markInsertion c p k).intervals = a)
    (hb : ∀ k, I (markInsertion c p k) = base)
    (he : v = base + ∑ i ∈ intervalPositions c p,
      (a' (markInterval p i).lengthen.intervals / a) • I (markInterval p i).lengthen) :
    IsIntervalMove c p (a • v) (fun m => a' m.intervals • I m) := by
  refine ⟨a • base, fun k => by simp only [hins, hb], ?_⟩
  rw [he, smul_add, smul_sum]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  rw [smul_smul, mul_div_cancel₀ _ ha]

theorem intervalAverage_weight (t : ℕ) (p : P) (a : ℂ) :
    (p.length.factorial : ℂ)⁻¹ * (a / (2 * Real.pi : ℂ) ^ (t + p.length - 1)) =
      intervalContourWeight (t + p.length) t a := by
  rw [intervalContourWeight, Nat.add_sub_cancel_left, div_mul_eq_div_div, div_eq_mul_inv _ (p.length.factorial : ℂ),
    mul_comm]

theorem IsIntervalMove.average (h : IsIntervalMove c p v I) :
    let J := fun m : MarkedIntervalList C => (m.intervals.length.factorial : ℂ)⁻¹ • I m
    (p.length.factorial : ℂ)⁻¹ • v =
      (∑ k, J (markInsertion c p k)) + ∑ i ∈ intervalPositions c p, J (markInterval p i).lengthen := by
  intro J
  obtain ⟨base, hb, rfl⟩ := h
  simp only [J, markInsertion_length, hb, sum_const, card_univ, Fintype.card_fin,
    MarkedIntervalList.lengthen_length, markInterval_intervals, smul_add, smul_sum]
  congr 1
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, Nat.factorial_succ, Nat.cast_mul,
    mul_inv_rev, mul_left_comm, mul_inv_cancel₀, mul_one]
  exact_mod_cast Nat.succ_ne_zero p.length

/-- The sum at two successive levels agrees after the orders of the tail
intervals are averaged. -/
theorem HasIntervalStep.average_eq (h : HasIntervalStep c w T U) :
    intervalAverage w T = intervalAverage (c ::ₘ w) U := by
  obtain ⟨I, hmove, he⟩ := h
  let J := fun m : MarkedIntervalList C => (m.intervals.length.factorial : ℂ)⁻¹ • I m
  unfold intervalAverage
  refine (sum_congr rfl fun p hp => (hmove p hp).average).trans ?_
  refine (sum_insert_join_intervalLists c w J).trans ?_
  apply sum_congr rfl
  intro q hq
  rw [he q hq, smul_sum]
  simp only [J, markInterval_intervals]

variable {n : ℕ}

/-- Labels remaining after the first `t` distinguished singletons. -/
def intervalTailLabels (L : Fin n → C) (t : ℕ) : Multiset C := (List.ofFn L).drop t

@[simp] theorem intervalTailLabels_end (L : Fin n → C) : intervalTailLabels L n = 0 := by
  simp [intervalTailLabels, List.drop_eq_nil_of_le]

theorem intervalTailLabels_eq_cons (L : Fin n → C) (i : Fin n) :
    intervalTailLabels L i = L i ::ₘ intervalTailLabels L (i.val + 1) := by
  have hi : i.val < (List.ofFn L).length := by simp
  unfold intervalTailLabels
  rw [List.drop_eq_getElem_cons hi]
  simp

/-- Starting at the all-singleton entry and applying one step per label
in reverse order gives the factorially weighted sum with no distinguished
intervals. -/
theorem intervalAverage_descent (L : Fin n → C) (E : ℕ → P → V)
    (h : ∀ i : Fin n, HasIntervalStep (L i) (intervalTailLabels L (i.val + 1))
      (E (i.val + 1)) (E i)) :
    E n [] = intervalAverage (intervalTailLabels L 0) (E 0) := by
  have aux (t : ℕ) (ht : t ≤ n) : intervalAverage (intervalTailLabels L t) (E t) =
      intervalAverage (intervalTailLabels L 0) (E 0) := by
    induction t with
    | zero => rfl
    | succ t ih =>
      have hstep := (h ⟨t, ht⟩).average_eq
      rw [← intervalTailLabels_eq_cons] at hstep
      exact hstep.trans (ih (Nat.le_of_succ_le ht))
  simpa [intervalAverage] using aux n le_rfl

end Langlands.Global.GeneralLinearResidual
