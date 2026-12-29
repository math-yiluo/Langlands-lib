import Langlands.GroupScheme.KottwitzHilbertProduct
import Mathlib.Tactic.LinearCombination

/-! # The real relative Hilbert sign from the number of positive entries -/

noncomputable section
open NumberField Finset
open scoped Classical

universe u
namespace Langlands.GroupScheme.KottwitzHilbert

private lemma ordered_pairs {n : ℕ} (s : Finset (Fin n)) :
    (∏ i ∈ s, ∏ j ∈ s, if i < j then (-1 : ℤˣ) else 1) = (-1) ^ (s.card.choose 2) := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have h : a ∉ s := fun e => (lt_irrefl a) (ha a e)
    have ht : (∏ j ∈ s, if a < j then (-1 : ℤˣ) else 1) = 1 := by
      exact prod_eq_one fun j hj => by simp [(ha j hj).not_gt]
    rw [prod_insert h, prod_insert h, ht, card_insert_of_notMem h,
      Nat.choose_succ_succ' _ 1, Nat.choose_one_right, pow_add, ← ih]
    simp only [lt_self_iff_false, ↓reduceIte, one_mul]
    rw [← prod_const, ← prod_mul_distrib]
    exact prod_congr rfl fun i hi => by rw [prod_insert h]; simp [ha i hi]

private lemma twice_choose (n : ℕ) : 2 * (n.choose 2 : ℤ) = n * ((n : ℤ) - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.choose_succ_succ _ 1, Nat.choose_one_right]
    push_cast
    linear_combination ih

private lemma exponent (p q : ℕ) :
    (-1 : ℤˣ) ^ p.choose 2 * (-1) ^ q.choose 2 * (-1) ^ (p*q) * (-1) ^ q =
      (-1) ^ (((p : ℤ) - q) / 2) := by
  rw [← pow_add, ← pow_add, ← pow_add, ← zpow_natCast]
  have h2 : (-1 : ℤˣ) ^ (2 : ℤ) = 1 := by decide
  rw [zpow_eq_zpow_emod _ h2, zpow_eq_zpow_emod (((p : ℤ) - q) / 2) h2]
  congr 1
  push_cast
  let d : ℤ := p - (q : ℤ)
  let k := d / 2
  have h : 2 * ((p.choose 2 : ℤ) + q.choose 2 + p*q + q) = d * (d - 1) + 4*p*q := by
    dsimp [d]
    linear_combination twice_choose p + twice_choose q
  have hd : d = 2*k ∨ d = 2*k+1 := by dsimp [k]; omega
  rcases hd with e|e
  · rw [e] at h
    ring_nf at h
    omega
  · rw [e] at h
    ring_nf at h
    omega

variable {F : Type u} [Field F] [NumberField F]
  (w : {w : InfinitePlace F // w.IsReal})

local notation "σ" => InfinitePlace.embedding_of_isReal (Subtype.property w)

private lemma negative_coefficient (x : F) : σ (coefficient x : F) < 0 ↔ 0 < σ x := by
  by_cases h : x = 0 <;> simp [coefficient, h]

private lemma real_eval (x y : F) : real w (coefficient x) (coefficient y) =
    if 0 < σ x ∧ 0 < σ y then -1 else 1 := by
  apply Units.ext
  apply Int.cast_injective (α := F)
  rw [real, sign_cast, KTheory.coe_infiniteHilbertSymbol_of_isReal _ w.2]
  simp only [negative_coefficient w, true_and, eq_self]
  split_ifs <;> simp_all

private lemma real_hasse {n : ℕ} (a : Fin n → F) : hasse (real w) a =
    (-1) ^ ((univ.filter fun i => 0 < σ (a i)).card.choose 2) := by
  rw [hasse, ← ordered_pairs, prod_filter]
  refine prod_congr rfl fun i _ => ?_
  by_cases hi : 0 < σ (a i)
  · simp only [hi, ↓reduceIte, prod_filter]
    refine prod_congr rfl fun j _ => ?_
    by_cases hj : 0 < σ (a j) <;> simp [real_eval, hi, hj]
  · simp [real_eval, hi]

/-- At a real place the relative sign uses half the difference in the positive counts,
with integer division valid for arbitrary counts. -/
theorem real_relative {m n : ℕ} (a : Fin m → F) (b : Fin n → F) :
    relative (real w) a b = (-1) ^
      ((((univ.filter fun i => 0 < σ (a i)).card : ℤ) -
        ((univ.filter fun j => 0 < σ (b j)).card : ℤ)) / 2) := by
  rw [relative, real_hasse, real_hasse, ← exponent]
  congr 1
  · congr 1
    rw [Nat.mul_comm, pow_mul, ← prod_const, prod_filter]
    refine prod_congr rfl fun i _ => ?_
    by_cases hi : 0 < σ (a i)
    · rw [← prod_const, prod_filter]
      simp [real_eval, hi]
    · simp [real_eval, hi]
  · rw [← prod_const, prod_filter]
    simp [real_eval]

end Langlands.GroupScheme.KottwitzHilbert
