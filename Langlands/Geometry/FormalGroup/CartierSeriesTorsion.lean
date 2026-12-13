import Langlands.Geometry.FormalGroup.CartierSeriesProjectionOperators
import Mathlib.RingTheory.Noetherian.Nilpotent

/-! # Torsion and the small coefficients of a Cartier series -/

noncomputable section

namespace Langlands.DieudonneCovectors.CartierSeries

open OrderDual

variable {p : ℕ} {R : Type*} [CommRing R]

private theorem restrict_exists (x : C p R) (P : ℚ → Prop) [DecidablePred P] :
    ∃ y : C p R, ∀ t, coeff y t = if P t then coeff x t else 0 := by
  refine ⟨ofCoeff p (fun t => if P t then coeff x t else 0) ?_ ?_, ?_⟩
  · apply (support_pwo x).mono
    intro q h
    change (if P (ofDual q) then coeff x (ofDual q) else 0) ≠ 0 at h
    split at h
    · exact h
    · contradiction
  · intro t h
    split at h
    · exact allowed_of_ne h
    · contradiction
  intro t
  rw [coeff_ofCoeff]
  split
  · rfl
  · rename_i h; rw [coeff_of_ge _ (le_of_not_gt h)]; simp

private theorem pow_support (x : C p R) (P : ℚ → Prop)
    (hP : ∀ a b, P a → P b → P (a+b)) (q : ℚ)
    (hx : ∀ t, coeff x t ≠ 0 → P (t-q)) (n : ℕ) (hn : 0 < n)
    (t : ℚ) (ht : coeff (x^n) t ≠ 0) : P (t - n*q) := by
  induction n generalizing t with
  | zero => omega
  | succ n ih =>
    by_cases h : n = 0
    · subst n; simpa using hx t (by simpa using ht)
    have hp : t < p := lt_of_not_ge (fun e => ht (coeff_of_ge _ e))
    rw [pow_succ, coeff_mul _ _ hp, finsum_eq_sum_of_support_subset _
      (s := (finite_pairs (x^n) x t).toFinset) (by
        intro i hi
        exact ((finite_pairs _ _ _).mem_toFinset).mpr ⟨left_ne_zero_of_mul hi, right_ne_zero_of_mul hi⟩)] at ht
    obtain ⟨i, _, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    rw [Nat.cast_succ, show t - ((n : ℚ)+1)*q = (i - n*q) + ((t-i) - q) by ring]
    exact hP _ _ (ih (Nat.pos_of_ne_zero h) _ (left_ne_zero_of_mul hi))
      (hx _ (right_ne_zero_of_mul hi))

variable [Fact p.Prime]

private theorem same_pow (x : C p R) (q : ℚ) (hx : ∀ t, coeff x t ≠ 0 → t = q)
    (n : ℕ) (hn : (n : ℚ)*q < p) (hq : 0 ≤ q) :
    coeff (x^n) (n*q) = coeff x q ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, coeff_mul _ _ hn, finsum_eq_single _ ((n : ℚ)*q)]
    · rw [Nat.cast_succ, add_mul, one_mul, add_sub_cancel_left,
        ih (by rw [Nat.cast_succ, add_mul, one_mul] at hn; linarith), pow_succ]
    intro i hi
    by_contra he
    have heq := hx _ (right_ne_zero_of_mul he)
    rw [Nat.cast_succ, add_mul, one_mul] at heq
    exact hi (by linarith)

variable [CharP R p]

/-- At each exponent surviving the cutoff, a power of Frobenius simply
raises the coefficient to the corresponding power and scales its index. -/
theorem coeff_pow_prime_pow (x : C p R) (n : ℕ) {q : ℚ} (hq : 0 ≤ q)
    (hn : (p : ℚ)^n * q < p) : coeff (x^(p^n)) ((p : ℚ)^n * q) = coeff x q ^ (p^n) := by
  obtain ⟨l, hl⟩ := restrict_exists x (· < q)
  obtain ⟨c, hc⟩ := restrict_exists x (· = q)
  obtain ⟨u, hu⟩ := restrict_exists x (q < ·)
  have he : x = l+c+u := by
    apply ext
    intro t
    rw [coeff_add, coeff_add, hl, hc, hu]
    rcases lt_trichotomy t q with h|h|h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  have hp := pow_pos (Fact.out : p.Prime).pos n
  have low : coeff (l^(p^n)) ((p : ℚ)^n * q) = 0 := by
    by_contra hf
    have h := pow_support l (· < 0) (fun _ _ => add_neg) q (fun t ht => by
      rw [hl] at ht; exact sub_neg.mpr (of_not_not fun h => ht (ite_eq_right h))) _ hp _ hf
    simp at h
  have high : coeff (u^(p^n)) ((p : ℚ)^n * q) = 0 := by
    by_contra hf
    have h := pow_support u (0 < ·) (fun _ _ => add_pos) q (fun t ht => by
      rw [hu] at ht; exact sub_pos.mpr (of_not_not fun h => ht (ite_eq_right h))) _ hp _ hf
    simp at h
  have mid := same_pow c q (fun t ht => by rw [hc] at ht; exact of_not_not fun h => ht (ite_eq_right h))
    (p^n) (by simpa using hn) hq
  rw [Nat.cast_pow, hc, ite_eq_left rfl] at mid
  conv_lhs => rw [he, add_pow_expChar_pow, add_pow_expChar_pow, coeff_add, coeff_add,
    low, high, zero_add, add_zero, mid]

/-- A normalized series of `p`-power order over a Noetherian ring of
characteristic `p` is projectable. -/
theorem projectable_of_pow_eq_one [IsNoetherianRing R] {x : C p R}
    (hx : coeff x 0 = 1) {n : ℕ} (hn : x^(p^n) = 1) : Projectable x := by
  have hp : (0 : ℚ) < p := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  refine ⟨hx, nilradical R, p / (p : ℚ)^n, IsNoetherianRing.isNilpotent_nilradical _,
    by positivity, ?_⟩
  intro t ht he
  have hb : (p : ℚ)^n * t < p := (lt_div_iff₀' (pow_pos hp _)).mp he
  apply mem_nilradical.mpr
  refine ⟨p^n, ?_⟩
  rw [← coeff_pow_prime_pow x n ht.le hb, hn, coeff_one, ite_eq_right (mul_pos (pow_pos hp _) ht).ne']

end Langlands.DieudonneCovectors.CartierSeries
