import Langlands.Endoscopy.Parameter.DualPairs
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # The numerical effects of the reductions for the tempered sign equation -/

noncomputable section
namespace Langlands.Endoscopy.Packet
open Parameter.DualPairs Multiset
open scoped Classical

/-- A good Jordan block, with its component generator value for one occurrence. -/
structure JordanEntry (α : Type*) where
  base : α
  length : ℕ
  value : ℂ

/-- The length of one half of the paired part, the good blocks with multiplicity,
and the representation sign. Lengths count Weil constituents. -/
structure SignData (α : Type*) where
  paired : ℕ
  rows : Multiset (JordanEntry α)
  sign : ℂ

namespace SignData
variable {α : Type*} (X : SignData α)

/-- Number of constituents, including both halves of the paired part. -/
def weight : ℕ := 2 * X.paired + (X.rows.map JordanEntry.length).sum

/-- Pair count after removing the opposite weights from each string. -/
def exponent : ℕ := X.paired + (X.rows.map fun j => j.length / 2).sum +
  pairCount id (X.rows.bind fun j => if Even j.length then 0 else {j.base})

/-- Product of the generator values at even lengths. -/
def value : ℂ := (X.rows.map fun j => if Even j.length then j.value else 1).prod

/-- The distinguished element equation with the computed parameter sign. -/
def Star : Prop := X.value = (-1 : ℂ) ^ X.exponent * X.sign

/-- Changes in length, generator values and representation sign in the four reductions.
Pair removal also allows equal lengths with equal values. -/
inductive Step : SignData α → SignData α → Prop
  | paired (q : ℕ) (u : Multiset (JordanEntry α)) (β : ℂ) (r : ℕ) (hr : 0 < r) :
    Step ⟨q + r, u, (-1) ^ r * β⟩ ⟨q,u,β⟩
  | two (q : ℕ) (u : Multiset (JordanEntry α)) (β : ℂ) (b : α) (x : ℂ) (m n : ℕ)
      (hx : x ^ 2 = 1) (hm : 0 < m) (hn : 0 < n) (h : Even m ↔ Even n) :
    Step ⟨q, ⟨b,m,x⟩ ::ₘ ⟨b,n,x⟩ ::ₘ u, (-1) ^ ((m+n)/2) * β⟩ ⟨q,u,β⟩
  | one (q : ℕ) (u : Multiset (JordanEntry α)) (β : ℂ) (b : α) (n : ℕ)
      (hn : 0 < n) (h : Even n) :
    Step ⟨q, ⟨b,n,1⟩ ::ₘ u, (-1) ^ (n/2) * β⟩ ⟨q,u,β⟩
  | shorten (q : ℕ) (u : Multiset (JordanEntry α)) (β : ℂ) (b : α) (x : ℂ) (n : ℕ)
      (hn : 0 < n) :
    Step ⟨q, ⟨b,n+2,x⟩ ::ₘ u, (-1) ^ (1 : ℕ) * β⟩ ⟨q, ⟨b,n,x⟩ ::ₘ u, β⟩

private theorem middle_pair (b : α) (M : Multiset α) :
    pairCount id ({b} + ({b} + M)) = 1 + pairCount id M := by
  simpa only [Multiset.map_id, card_singleton, add_assoc] using
    pairCount_add (D := id) (fun _ => rfl) (Multiset.map_id M) ({b} : Multiset α)

variable {X Y : SignData α}

theorem Step.effect (h : Step X Y) : ∃ k : ℕ, 0 < k ∧ X.weight = Y.weight + 2*k ∧
    X.exponent = Y.exponent + k ∧ X.value = Y.value ∧ X.sign = (-1) ^ k * Y.sign := by
  cases h with
  | paired q u β r hr =>
    refine ⟨r,hr,?_,?_,rfl,rfl⟩
    · simp only [weight]; omega
    · simp only [exponent]; omega
  | two q u β b x m n hx hm hn hp =>
    refine ⟨(m+n)/2, by omega, ?_, ?_, ?_, rfl⟩
    · simp only [weight, map_cons, sum_cons]
      rw [Nat.even_iff, Nat.even_iff] at hp
      omega
    · by_cases he : Even m
      · have he' := hp.mp he
        simp only [exponent, map_cons, sum_cons, cons_bind, he, he', ite_true, zero_add]
        rw [Nat.even_iff] at he he'
        omega
      · have he' := mt hp.mpr he
        simp only [exponent, map_cons, sum_cons, cons_bind, he, he', ite_false, middle_pair]
        rw [Nat.even_iff] at he he'
        omega
    · by_cases he : Even m
      · simp only [value, map_cons, prod_cons, he, hp.mp he, ite_true, ← mul_assoc, ← sq, hx, one_mul]
      · simp only [value, map_cons, prod_cons, he, mt hp.mpr he, ite_false, one_mul]
  | one q u β b n hn he =>
    refine ⟨n/2, ?_, ?_, ?_, ?_, rfl⟩
    · rw [Nat.even_iff] at he; omega
    · simp only [weight, map_cons, sum_cons]
      rw [Nat.even_iff] at he
      omega
    · simp only [exponent, map_cons, sum_cons, cons_bind, he, ite_true, zero_add]
      omega
    · simp [value]
  | shorten q u β b x n hn =>
    have he : Even (n+2) ↔ Even n := by rw [Nat.even_iff, Nat.even_iff]; omega
    refine ⟨1,by decide,?_,?_,?_,rfl⟩
    · simp only [weight, map_cons, sum_cons]; omega
    · simp only [exponent, map_cons, sum_cons, cons_bind, he]
      omega
    · simp only [value, map_cons, prod_cons, he]

theorem Step.weight_lt (h : Step X Y) : Y.weight < X.weight := by
  obtain ⟨k,hk,he,_⟩ := h.effect
  omega

theorem Step.star_iff (h : Step X Y) : X.Star ↔ Y.Star := by
  obtain ⟨k,_,_,he,hv,hs⟩ := h.effect
  rw [Star, Star, he, hv, hs, pow_add, mul_assoc, ← mul_assoc ((-1 : ℂ) ^ k),
    ← sq, ← pow_mul, mul_comm k 2, pow_mul, neg_one_sq, one_pow, one_mul]

end SignData
end Langlands.Endoscopy.Packet
