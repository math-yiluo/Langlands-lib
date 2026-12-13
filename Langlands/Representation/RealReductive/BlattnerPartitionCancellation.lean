import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Basic.Finite.Prod
import Mathlib.Tactic.Linarith

/-! # Cancellation of roots in multiset partition counts -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

variable {M : Type*} [AddCommGroup M]

/-- Multiset partitions with parts in `P` and total `x`, as in the Blattner count. -/
abbrev Partitions (P : Set M) (x : M) :=
  {m : Multiset M // (∀ a ∈ m, a ∈ P) ∧ m.sum = x}

variable {P : Set M} (p : M →+ ℝ) (hp : ∀ a ∈ P, 0 < p a)

include hp in
private theorem count_bound [DecidableEq M] (a : M) (m : Multiset M)
    (hm : ∀ b ∈ m, b ∈ P) : (m.count a : ℝ) * p a ≤ p m.sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | @cons b m ih =>
    have hb := hp b (hm _ (Multiset.mem_cons_self _ _))
    have h := ih (fun c hc => hm c (Multiset.mem_cons_of_mem hc))
    rw [Multiset.sum_cons, map_add]
    by_cases hab : a = b
    · subst b
      rw [Multiset.count_cons_self, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      linarith
    · rw [Multiset.count_cons_of_ne hab]
      linarith

include hp in
theorem finite_partitions (hP : P.Finite) (x : M) : Finite (Partitions P x) := by
  classical
  let : Finite P := hP
  choose n hn using fun a : P => exists_nat_gt (p x / p a)
  have h (m : Partitions P x) (a : P) : m.val.count a.val < n a := by
    have hb := count_bound p hp a.val m.val m.property.1
    rw [m.property.2] at hb
    exact_mod_cast ((le_div_iff₀ (hp a a.property)).mpr hb).trans_lt (hn a)
  let f (m : Partitions P x) (a : P) : Fin (n a) := ⟨_, h m a⟩
  apply Finite.of_injective f
  intro m m' he
  apply Subtype.ext
  apply Multiset.ext'
  intro a
  by_cases ha : a ∈ P
  · exact congrArg Fin.val (congrFun he ⟨a, ha⟩)
  · rw [Multiset.count_eq_zero_of_notMem (fun h => ha (m.property.1 a h)),
      Multiset.count_eq_zero_of_notMem (fun h => ha (m'.property.1 a h))]

/-- Decompose partitions into those avoiding `a` and those obtained by adding `a`. -/
def partitionSplit (a : M) (ha : a ∈ P) (x : M) :
    (Partitions (P \ {a}) x ⊕ Partitions P (x - a)) ≃ Partitions P x := by
  classical
  let f : Partitions (P \ {a}) x → Partitions P x := fun m =>
    ⟨m.val, fun b hb => (m.property.1 b hb).1, m.property.2⟩
  let g : Partitions P (x - a) → Partitions P x := fun m =>
    ⟨a ::ₘ m.val, fun b hb => (Multiset.mem_cons.mp hb).elim (fun h => h.symm ▸ ha)
      (m.property.1 b), by rw [Multiset.sum_cons, m.property.2, add_sub_cancel]⟩
  have hfg (m : Partitions (P \ {a}) x) (n : Partitions P (x - a)) : f m ≠ g n := by
    intro h
    have hm : a ∈ (f m).val := h.symm ▸ (show a ∈ (g n).val from Multiset.mem_cons_self _ _)
    exact (m.property.1 a hm).2 rfl
  refine Equiv.ofBijective (Sum.elim f g) ⟨?_, ?_⟩
  · rintro (m | m) (n | n) h
    · exact congrArg Sum.inl (Subtype.ext (congrArg (fun y : Partitions P x => y.val) h))
    · exact (hfg m n h).elim
    · exact (hfg n m h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext ((Multiset.cons_inj_right a).mp (congrArg Subtype.val h)))
  · intro m
    by_cases h : a ∈ m.val
    · have he : (m.val.erase a).sum = x - a := by
        rw [eq_sub_iff_add_eq, add_comm, ← Multiset.sum_cons, Multiset.cons_erase h, m.property.2]
      refine ⟨Sum.inr ⟨m.val.erase a, fun b hb => m.property.1 b (Multiset.mem_of_mem_erase hb), he⟩,
        Subtype.ext (Multiset.cons_erase h)⟩
    · exact ⟨Sum.inl ⟨m.val, fun b hb => ⟨m.property.1 b hb, fun he =>
        h ((show b = a from he) ▸ hb)⟩, m.property.2⟩, rfl⟩

include hp in
theorem card_partitions_remove (hP : P.Finite) (a : M) (ha : a ∈ P) (x : M) :
    (Nat.card (Partitions P x) : ℤ) - Nat.card (Partitions P (x - a)) =
      Nat.card (Partitions (P \ {a}) x) := by
  have := finite_partitions p hp hP (x - a)
  have := finite_partitions (P := P \ {a}) p (fun b hb => hp b hb.1) (hP.subset Set.sdiff_subset) x
  rw [← Nat.card_congr (partitionSplit a ha x), Nat.card_sum, Nat.cast_add, add_sub_cancel_right]

include hp in
/-- The alternating sum of translates by negative subset sums removes exactly the
parts in `C` from the partition count. -/
theorem partition_cancellation (hP : P.Finite) (C : Finset M) (hC : ↑C ⊆ P) (x : M) :
    (∑ S ∈ C.powerset, (-1 : ℤ) ^ S.card * Nat.card (Partitions P (x - ∑ a ∈ S, a))) =
      Nat.card (Partitions (P \ ↑C) x) := by
  classical
  induction C using Finset.induction_on generalizing x with
  | empty => simp
  | @insert a C ha ih =>
    have hC' : ↑C ⊆ P := fun b hb => hC (Finset.mem_insert_of_mem hb)
    have ha' : a ∈ P \ ↑C := ⟨hC (Finset.mem_insert_self _ _), ha⟩
    have hset : P \ (↑(insert a C) : Set M) = (P \ ↑C) \ {a} := by
      ext b
      simp only [Set.mem_sdiff, Finset.mem_coe, Finset.mem_insert, Set.mem_singleton_iff]
      tauto
    rw [Finset.sum_powerset_insert ha, ih hC' x, hset, ← card_partitions_remove p
      (fun b hb => hp b hb.1) (hP.subset Set.sdiff_subset) a ha' x, sub_eq_add_neg,
      ← ih hC' (x - a), ← Finset.sum_neg_distrib]
    congr 1
    refine Finset.sum_congr rfl fun S hS => ?_
    have h : a ∉ S := fun haS => ha (Finset.mem_powerset.mp hS haS)
    rw [Finset.card_insert_of_notMem h, Finset.sum_insert h, pow_succ, mul_neg_one,
      neg_mul, sub_add_eq_sub_sub]

end Langlands.RealReductive.Zuckerman
