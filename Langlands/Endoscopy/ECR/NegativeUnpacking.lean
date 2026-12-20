import Langlands.Endoscopy.ECR.NegativePacking

/-! # Detecting an additional singleton behind a nested induction -/

namespace Langlands.Endoscopy.ECR.NegativePacking
open Multiset

/-- `F A t` allows an arbitrary residual factor after the specified prefix.
The operations peel one endpoint, or move a singleton past a segment
containing it. In `cut` a factor after the prefix is left unspecified. -/
structure PrefixRules (F : Multiset ℕ → List (ℕ × ℕ) → Prop) : Prop where
  unit : ∀ {A t}, F (0 ::ₘ A) t → F A ((0,0) :: t)
  peel : ∀ {A i t}, F ((i+1) ::ₘ A) t → F (i ::ₘ A) ((i+1,i+1) :: t)
  commute : ∀ {A i j}, j ≤ i → F (i ::ₘ A) [(j,j)] → F A [(j,j),(0,i)]
  cut : ∀ {A i j}, F A [(j,j),(0,i+1)] → F A [(j,j),(0,i)]
  restore : ∀ {A i j}, j ≤ i → F A [(j,j),(0,i)] → F (i ::ₘ A) [(j,j)]

/-- Prefix after all columns up to `i` have been packed. -/
def through (k : ℕ → ℕ) (i : ℕ) := shorterSegments id i k + replicate (k i) i

variable {F : Multiset ℕ → List (ℕ × ℕ) → Prop} {k : ℕ → ℕ}
  {n : ℕ} (H : PrefixRules F)

private theorem closeRow {i : ℕ} (h : k (i+1) ≤ k i) :
    shorterSegments id (i+1) k + replicate (k (i+1)) i = through k i := by
  rw [shorterSegments_succ, id_eq, add_assoc, ← replicate_add, Nat.sub_add_cancel h, through]

include H

private theorem units {A : Multiset ℕ} {t} {r : ℕ} (h : F (A + replicate r 0) t) :
    F A (List.replicate r (0,0) ++ t) := by
  induction r generalizing t with
  | zero => simpa using h
  | succ r ih =>
    rw [replicate_succ, Multiset.add_cons] at h
    rw [List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (H.unit h)

private theorem peelRow {A : Multiset ℕ} {t} {r i : ℕ}
    (h : F (A + replicate r (i+1)) t) :
    F (A + replicate r i) (List.replicate r (i+1,i+1) ++ t) := by
  induction r generalizing A t with
  | zero => simpa using h
  | succ r ih =>
    rw [replicate_succ, Multiset.add_cons] at h
    rw [replicate_succ, Multiset.add_cons, ← Multiset.cons_add,
      List.replicate_succ', List.append_assoc, List.singleton_append]
    exact ih (by rw [Multiset.cons_add]; exact H.peel h)

/-- Expose all singleton rows through the current index, preserving the suffix. -/
theorem unpack {t} (hd : ∀ i, i < n → k (i+1) ≤ k i) (h : F (through k n) t) :
    F 0 (word k (n+1) ++ t) := by
  induction n generalizing t with
  | zero =>
    rw [word, word, List.nil_append]
    apply units H
    simpa [through, shorterSegments] using h
  | succ n ih =>
    rw [word, List.append_assoc]
    apply ih (fun i hi => hd i (by omega))
    rw [← closeRow (hd n (Nat.lt_succ_self _))]
    exact peelRow H h

private theorem cutRow {A : Multiset ℕ} {r i j : ℕ} (hj : j ≤ i)
    (h : F (A + replicate r (i+1)) [(j,j)]) : F (A + replicate r i) [(j,j)] := by
  induction r generalizing A with
  | zero => simpa using h
  | succ r ih =>
    rw [replicate_succ, Multiset.add_cons] at h
    rw [replicate_succ, Multiset.add_cons, ← Multiset.cons_add]
    apply ih
    rw [Multiset.cons_add]
    exact H.restore hj (H.cut (H.commute (Nat.le_succ_of_le hj) h))

/-- Shorten the longer segments without losing the additional singleton.
First move it to the left of the segment being shortened. It is still
contained in that segment after shortening, so it can move back. -/
theorem extra {j : ℕ} (hd : ∀ i, i < n → k (i+1) ≤ k i) (hj : j ≤ n)
    (h : F (through k n) [(j,j)]) : F 0 (word k (j+1) ++ [(j,j)]) := by
  induction n with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hj
    exact unpack H hd h
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hj with rfl | hlt
    · exact unpack H hd h
    · apply ih (fun i hi => hd i (by omega)) (Nat.le_of_lt_succ hlt)
      rw [← closeRow (hd n (Nat.lt_succ_self _))]
      exact cutRow H (Nat.le_of_lt_succ hlt) h

/-- An extra factor in the range of the string contradicts one highest
order, even when several consecutive orders are equal. -/
theorem noExtra (hs : k (n+1) = 0) (hd : ∀ i, i < n → k (i+1) ≤ k i)
    (hm : ∀ j, j ≤ n → ¬ F 0 (word k (j+1) ++ [(j,j)])) (j : ℕ) (hj : j ≤ n) :
    ¬ F (negativeSegments id n k) [(j,j)] := by
  rw [negativeSegments_last _ _ _ hs]
  exact fun h => hm j hj (extra H hd hj h)

omit H in
/-- An exponent off the string and unlinked to all its segments can pass to
 the front. `B A` records such a singleton after the multiset `A`. -/
theorem noDistant {B : Multiset ℕ → Prop} (hm : ¬ B 0)
    (hc : ∀ z A, z ≤ n → B (z ::ₘ A) → B A) : ¬ B (negativeSegments id n k) := by
  have aux (i : ℕ) (hi : i ≤ n+1) : ¬ B (shorterSegments id i k) := by
    induction i with
    | zero => simpa [shorterSegments] using hm
    | succ i ih =>
      rw [shorterSegments_succ, id_eq]
      suffices ∀ r, ¬ B (shorterSegments id i k + replicate r i) from this _
      intro r
      induction r with
      | zero => simpa using ih (by omega)
      | succ r hr =>
        rw [replicate_succ, Multiset.add_cons]
        exact fun h => hr (hc i _ (by omega) h)
  exact aux (n+1) le_rfl

end Langlands.Endoscopy.ECR.NegativePacking
