import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Cancellation of block order sums across a partition -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.KazhdanPatterson.Chambers

open Finset
variable {ι : Type*} [DecidableEq ι] (z : ι → ℂ) (w : ι → ι → ℂ)

/-- The sum over orders of `s` with an extra incoming denominator from `t`. -/
def tail (s : Finset ι) (t : ℂ) : ℂ :=
  if s = ∅ then 1 else ∑ i ∈ s.attach, (t - z i.val)⁻¹ *
    ((∏ j ∈ s.erase i.val, w i.val j) * tail (s.erase i.val) (z i.val))
termination_by s.card
decreasing_by exact card_erase_lt_of_mem i.property

/-- Contribution of orders starting at one prescribed block. -/
def head (s : Finset ι) (i : ι) : ℂ :=
  (∏ j ∈ s.erase i, w i j) * tail z w (s.erase i) (z i)

/-- The numerator uses one factor for every ordered pair of blocks in the
chosen order. The denominator uses consecutive differences only. -/
def chamberSum (s : Finset ι) : ℂ := ∑ i ∈ s, head z w s i

variable {z w} {s t : Finset ι}

theorem tail_nonempty (hs : s.Nonempty) (a : ℂ) :
    tail z w s a = ∑ i ∈ s, (a - z i)⁻¹ * head z w s i := by
  rw [tail, ite_eq_right hs.ne_empty, ← sum_attach s (fun i => (a - z i)⁻¹ * head z w s i)]
  rfl

/-- A cut across which all pair factors are one. -/
def Split (w : ι → ι → ℂ) (s t : Finset ι) : Prop :=
  ∀ i ∈ s, ∀ j ∈ t, w i j = 1 ∧ w j i = 1

omit [DecidableEq ι] in
theorem Split.symm (h : Split w s t) : Split w t s :=
  fun j hj i hi => (h i hi j hj).symm

private theorem split_head (hd : Disjoint s t) (hw : Split w s t) {i : ι} (hi : i ∈ s)
    (h : tail z w (s.erase i ∪ t) (z i) = tail z w (s.erase i) (z i) * tail z w t (z i)) :
    head z w (s ∪ t) i = head z w s i * tail z w t (z i) := by
  have hn : i ∉ t := disjoint_left.mp hd hi
  unfold head
  rw [erase_union_distrib, erase_eq_of_notMem hn, h, prod_union (hd.mono_left (erase_subset _ _)),
    prod_eq_one (fun j hj => (hw i hi j hj).1), mul_one, mul_assoc]

private theorem split_sum (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t)
    (h : ∀ i ∈ s, head z w (s ∪ t) i = head z w s i * tail z w t (z i))
    (h' : ∀ j ∈ t, head z w (s ∪ t) j = head z w t j * tail z w s (z j))
    (f : ι → ℂ) :
    ∑ i ∈ s ∪ t, f i * head z w (s ∪ t) i =
      ∑ i ∈ s, ∑ j ∈ t,
        ((f i - f j) / (z i - z j)) * (head z w s i * head z w t j) := by
  rw [sum_union hd]
  have he (a b : Finset ι) (hb : b.Nonempty)
      (ha : ∀ i ∈ a, head z w (s ∪ t) i = head z w a i * tail z w b (z i)) :
      ∑ i ∈ a, f i * head z w (s ∪ t) i =
        ∑ i ∈ a, ∑ j ∈ b, f i * (head z w a i * ((z i - z j)⁻¹ * head z w b j)) := by
    apply sum_congr rfl
    intro i hi
    rw [ha i hi, tail_nonempty hb, mul_sum, mul_sum]
  rw [he s t ht h, he t s hs h', sum_comm (s := t), ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  rw [show z j - z i = -(z i - z j) by ring, inv_neg, div_eq_mul_inv]
  ring

private theorem factor_tail {s t : Finset ι} (hz : Function.Injective z) (hd : Disjoint s t) (hw : Split w s t)
    (a : ℂ) (ha : ∀ i ∈ s ∪ t, a ≠ z i) :
    tail z w (s ∪ t) a = tail z w s a * tail z w t a := by
  by_cases hs : s = ∅
  · subst s
    rw [empty_union, show tail z w ∅ a = 1 by rw [tail, ite_eq_left rfl], one_mul]
  by_cases ht : t = ∅
  · subst t
    rw [union_empty, show tail z w ∅ a = 1 by rw [tail, ite_eq_left rfl], mul_one]
  have h (i : ι) (hi : i ∈ s) :
      head z w (s ∪ t) i = head z w s i * tail z w t (z i) := by
    apply split_head hd hw hi
    apply factor_tail (s := s.erase i) hz (hd.mono_left (erase_subset _ _))
      (fun k hk => hw k (mem_of_mem_erase hk)) (z i)
    intro j hj he
    obtain rfl := hz he
    exact (mem_union.mp hj).elim (notMem_erase _ _) (disjoint_left.mp hd hi)
  have h' (j : ι) (hj : j ∈ t) :
      head z w (s ∪ t) j = head z w t j * tail z w s (z j) := by
    rw [union_comm]
    apply split_head hd.symm hw.symm hj
    apply factor_tail (s := t.erase j) (t := s) hz (hd.symm.mono_left (erase_subset _ _))
      (fun k hk => hw.symm k (mem_of_mem_erase hk)) (z j)
    intro i hi he
    obtain rfl := hz he
    exact (mem_union.mp hi).elim (notMem_erase _ _) (disjoint_left.mp hd.symm hj)
  have hs' := nonempty_iff_ne_empty.mpr hs
  have ht' := nonempty_iff_ne_empty.mpr ht
  rw [tail_nonempty (hs'.mono subset_union_left), split_sum hs' ht' hd h h' (fun i => (a - z i)⁻¹),
    tail_nonempty hs', tail_nonempty ht', sum_mul]
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hi' := sub_ne_zero.mpr (ha i (mem_union_left _ hi))
  have hj' := sub_ne_zero.mpr (ha j (mem_union_right _ hj))
  have hij : z i - z j ≠ 0 := sub_ne_zero.mpr fun he =>
    disjoint_left.mp hd hi (hz he ▸ hj)
  field_simp
  ring
termination_by s.card + t.card
decreasing_by
  · exact Nat.add_lt_add_right (card_erase_lt_of_mem hi) _
  · have := card_erase_lt_of_mem hj
    omega

theorem chamberSum_zero_of_split (hz : Function.Injective z) (hs : s.Nonempty) (ht : t.Nonempty)
    (hd : Disjoint s t) (hw : Split w s t) : chamberSum z w (s ∪ t) = 0 := by
  have h {p q : Finset ι} (d : Disjoint p q) (e : Split w p q) (i : ι) (hi : i ∈ p) :
      head z w (p ∪ q) i = head z w p i * tail z w q (z i) := by
    apply split_head d e hi
    apply factor_tail (s := p.erase i) hz (d.mono_left (erase_subset _ _))
      (fun k hk => e k (mem_of_mem_erase hk)) (z i)
    intro j hj he
    obtain rfl := hz he
    exact (mem_union.mp hj).elim (notMem_erase _ _) (disjoint_left.mp d hi)
  have he := split_sum hs ht hd (h hd hw) (by rw [union_comm]; exact h hd.symm hw.symm)
    (fun _ => 1)
  simpa [chamberSum] using he

/-- A nonconstant block scalar separates the blocks into at least two
parts. Only the factors within a part may be nontrivial. -/
theorem chamberSum_zero_of_separation [Fintype ι] (hz : Function.Injective z)
    {α : Type*} (b : ι → α) {i j : ι} (hij : b i ≠ b j)
    (hw : ∀ k l, b k ≠ b l → w k l = 1) : chamberSum z w univ = 0 := by
  classical
  let p := fun k => b k = b i
  let u := univ.filter p
  let v := univ.filter fun k => ¬p k
  have hu : u.Nonempty := ⟨i, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have hv : v.Nonempty := ⟨j, mem_filter.mpr ⟨mem_univ _, hij.symm⟩⟩
  have hd : Disjoint u v := disjoint_left.mpr fun _ hk hl =>
    (mem_filter.mp hl).2 (mem_filter.mp hk).2
  have he : u ∪ v = univ := filter_union_filter_not_eq p _
  rw [← he]
  apply chamberSum_zero_of_split hz hu hv hd
  intro k hk l hl
  have hkl : b k ≠ b l := fun h => (mem_filter.mp hl).2 (h.symm.trans (mem_filter.mp hk).2)
  exact ⟨hw k l hkl, hw l k hkl.symm⟩

end Langlands.KazhdanPatterson.Chambers
