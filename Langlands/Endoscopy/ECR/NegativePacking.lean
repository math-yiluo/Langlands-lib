import Langlands.Endoscopy.ECR.NegativeString

/-! # Packing a string of negative singleton factors into nested segments -/

namespace Langlands.Endoscopy.ECR.NegativePacking
open Multiset

/-- Ordered singleton factors in the injection into an induction with fixed
residual representation. Indices are offsets from the first exponent. -/
def word (k : ℕ → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | i+1 => word k i ++ List.replicate (k i) (i,i)

/-- `E A t` means that the given irreducible embeds in the induction with
initial nested segments `[0,z]` for `z ∈ A`, followed by the ordered factors
in `t` and the fixed residual representation. The two branches of `exchange`
come from a transposition and the kernel of a transposition. -/
structure Rules (E : Multiset ℕ → List (ℕ × ℕ) → Prop) : Prop where
  absorb : ∀ {z A t}, E A ((0,z) :: t) → E (z ::ₘ A) t
  exchange : ∀ {z i A t}, E (z ::ₘ A) ((i+1,i+1) :: t) →
    E A ((i+1,i+1) :: (0,z) :: t) ∨ (z = i ∧ E ((i+1) ::ₘ A) t)
  maximal : ∀ {i t}, ¬ E 0 ((i+1,i+1) :: t)

variable {E : Multiset ℕ → List (ℕ × ℕ) → Prop} (H : Rules E)

include H

/-- The new singleton must join one of the preceding segments. If it could
pass all of them the next larger derivative would occur on the original row. -/
theorem slide {i : ℕ} {A : Multiset ℕ} {t : List (ℕ × ℕ)}
    (h : E A ((i+1,i+1) :: t)) : ∃ B, A = i ::ₘ B ∧ E ((i+1) ::ₘ B) t := by
  induction A using Multiset.induction_on generalizing t with
  | empty => exact (H.maximal h).elim
  | @cons z A ih =>
    rcases H.exchange h with hs | ⟨rfl, hj⟩
    · obtain ⟨B, rfl, hb⟩ := ih hs
      exact ⟨z ::ₘ B, cons_swap _ _ _, (cons_swap z (i+1) B) ▸ H.absorb hb⟩
    · exact ⟨A, rfl, hj⟩

/-- All singletons in a row must join distinct copies of the preceding
longest segment. A second singleton cannot extend the same copy again. -/
theorem packRow {i r s : ℕ} {A : Multiset ℕ} {t : List (ℕ × ℕ)}
    (ha : i ∉ A) (h : E (A + replicate r i) (List.replicate s (i+1,i+1) ++ t)) :
    s ≤ r ∧ E (A + replicate (r-s) i + replicate s (i+1)) t := by
  induction s generalizing A r with
  | zero => exact ⟨Nat.zero_le _, by simpa using h⟩
  | succ s ih =>
    rw [List.replicate_succ, List.cons_append] at h
    obtain ⟨B, he, hb⟩ := slide H h
    cases r with
    | zero =>
      simp only [replicate_zero, add_zero] at he
      exact (ha (he.symm ▸ mem_cons_self _ _)).elim
    | succ r =>
      rw [replicate_succ, Multiset.add_cons, cons_inj_right] at he
      subst B
      rw [← Multiset.cons_add] at hb
      obtain ⟨hle, hf⟩ := ih (by simp [ha]) hb
      refine ⟨Nat.succ_le_succ hle, ?_⟩
      rwa [Nat.succ_sub_succ_eq_sub, replicate_succ (i+1), Multiset.add_cons,
        ← Multiset.cons_add, ← Multiset.cons_add]

private theorem firstRow {r : ℕ} {A : Multiset ℕ} {t : List (ℕ × ℕ)}
    (h : E A (List.replicate r (0,0) ++ t)) : E (A + replicate r 0) t := by
  induction r generalizing A with
  | zero => simpa using h
  | succ r ih =>
    rw [List.replicate_succ, List.cons_append] at h
    rw [replicate_succ, Multiset.add_cons, ← Multiset.cons_add]
    exact ih (H.absorb h)

omit H in
private theorem lt_of_mem {i z : ℕ} {k : ℕ → ℕ} (hz : z ∈ shorterSegments id i k) : z < i := by
  induction i with
  | zero => simp [shorterSegments] at hz
  | succ i ih =>
    rw [shorterSegments_succ, mem_add, mem_replicate] at hz
    rcases hz with h | ⟨_, rfl⟩
    · exact Nat.lt_succ_of_lt (ih h)
    · exact Nat.lt_succ_self _

/-- The partial injection in the induction of C.5.1 with arbitrary remaining
factors. Exactly `k i` longest segments are available at the next step. -/
theorem partialPacking {k : ℕ → ℕ} {i : ℕ} {t : List (ℕ × ℕ)}
    (h : E 0 (word k (i+1) ++ t)) :
    (∀ j, j < i → k (j+1) ≤ k j) ∧ E (shorterSegments id i k + replicate (k i) i) t := by
  induction i generalizing t with
  | zero =>
    simp only [word, List.nil_append] at h
    exact ⟨by simp, by simpa [shorterSegments] using firstRow H h⟩
  | succ i ih =>
    rw [word, List.append_assoc] at h
    obtain ⟨hp, he⟩ := ih h
    obtain ⟨hl, hf⟩ := packRow H (fun hm => (Nat.lt_irrefl i) (lt_of_mem hm)) he
    refine ⟨fun j hj => ?_, by simpa only [shorterSegments_succ, id_eq] using hf⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl | hj'
    · exact hl
    · exact hp _ hj'

/-- Monotonicity and the injection (♮) of C.5.1 from one local exchange
at a time. The conclusion also covers a string of length one. -/
theorem pack {k : ℕ → ℕ} {n : ℕ} (hs : k (n+1) = 0) (h : E 0 (word k (n+1))) :
    (∀ j, j < n → k (j+1) ≤ k j) ∧ E (negativeSegments id n k) [] := by
  rw [negativeSegments_last _ _ _ hs]
  exact partialPacking H (by rwa [List.append_nil])

end Langlands.Endoscopy.ECR.NegativePacking
