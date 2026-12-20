import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Multiset.Replicate
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # Standard data at the end of a maximal string of negative derivatives -/

namespace Langlands.Endoscopy.ECR
open Multiset
variable {Δ T : Type*} (seg : ℕ → Δ) (n : ℕ) (k : ℕ → ℕ)

/-- For `seg i = [x,x+i]`, the segments ending strictly before `x+n`. -/
def shorterSegments : Multiset Δ :=
  ∑ i ∈ Finset.range n, replicate (k i - k (i+1)) (seg i)

/-- The full string, using `k (n+1) = 0` for the last multiplicity. -/
def negativeSegments : Multiset Δ := shorterSegments seg (n+1) k

/-- The standard data conclusion of C.5.1. Index zero denotes the exponent
`-x`, and the last derivative is taken at `-(x+n)`. The tail is an
isomorphism class. -/
structure NegativeStringResult (m m' : Multiset Δ) (τ τ' : T) : Prop where
  positive : ∀ i, i ≤ n → 0 < k i
  stop : k (n+1) = 0
  decreasing : ∀ i, i < n → k (i+1) ≤ k i
  tail : τ = τ'
  segments : m = m' + negativeSegments seg n k

theorem shorterSegments_succ : shorterSegments seg (n+1) k =
    shorterSegments seg n k + replicate (k n - k (n+1)) (seg n) :=
  Finset.sum_range_succ _ _

theorem negativeSegments_last (h : k (n+1) = 0) : negativeSegments seg n k =
    shorterSegments seg n k + replicate (k n) (seg n) := by
  rw [negativeSegments, shorterSegments_succ, h, Nat.sub_zero]

/-- The number of completed segments plus those still open is the initial order. -/
theorem shorterSegments_card (h : ∀ i, i < n → k (i+1) ≤ k i) :
    card (shorterSegments seg n k) + k n = k 0 := by
  induction n with
  | zero => simp [shorterSegments]
  | succ n ih =>
    rw [shorterSegments_succ, card_add, card_replicate, add_assoc,
      Nat.sub_add_cancel (h n (Nat.lt_succ_self n))]
    exact ih (fun i hi => h i (Nat.lt_succ_of_lt hi))

namespace NegativeStringResult
variable {seg n k} {m m' : Multiset Δ} {τ τ' : T} (H : NegativeStringResult seg n k m m' τ τ')
include H

theorem card_eq : card m = card m' + k 0 := by
  rw [H.segments, negativeSegments_last _ _ _ H.stop, card_add, card_add, card_replicate,
    shorterSegments_card _ _ _ H.decreasing]

/-- Only the first derivative is taken, with any positive multiplicity. -/
theorem single (hn : n = 0) : m = m' + replicate (k 0) (seg 0) := by
  rw [H.segments, negativeSegments_last _ _ _ H.stop, hn]
  simp [shorterSegments]

/-- The long segment survives even when its two endpoints coincide. -/
theorem one_after_first (h : ∀ i, 0 < i → i ≤ n → k i = 1) :
    m = m' + (replicate (k 0 - 1) (seg 0) + {seg n}) := by
  rw [H.segments, negativeSegments_last _ _ _ H.stop]
  by_cases hn : n = 0
  · have h0 := H.positive 0 (Nat.zero_le n)
    rw [hn, show shorterSegments seg 0 k = 0 by simp [shorterSegments], zero_add,
      ← replicate_one, ← replicate_add, Nat.sub_add_cancel h0]
  have h0 : 0 < n := Nat.pos_of_ne_zero hn
  have hs : shorterSegments seg n k = replicate (k 0 - 1) (seg 0) := by
    unfold shorterSegments
    rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr h0), h 1 Nat.one_pos h0]
    intro i hi hne
    have hi' := Finset.mem_range.mp hi
    rw [h i (Nat.pos_of_ne_zero hne) hi'.le, h (i+1) (Nat.succ_pos i) hi', Nat.sub_self,
      replicate_zero]
  rw [hs, h n h0 le_rfl, replicate_one]

end NegativeStringResult
end Langlands.Endoscopy.ECR
