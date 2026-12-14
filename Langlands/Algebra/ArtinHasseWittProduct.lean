import Langlands.Algebra.ArtinHasseProjection
import Mathlib.RingTheory.WittVector.Teichmuller

/-! # Finite Artin–Hasse products of Witt vectors -/

noncomputable section

namespace Langlands.ArtinHasse

open PowerSeries

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]
  (a : ℤ_[p] →+* R)

/-- Artin–Hasse factors for Witt coordinates from zero through `m`. -/
def wittProduct (x : WittVector p R) (m : ℕ) : R⟦X⟧ :=
  ∏ i ∈ Finset.range (m+1), piece a (x.coeff i) (p^i)

@[simp] theorem wittProduct_constant (x : WittVector p R) (m : ℕ) :
    constantCoeff (wittProduct a x m) = 1 := by simp [wittProduct]

theorem map_wittProduct (b : R →+* S) (x : WittVector p R) (m : ℕ) :
    PowerSeries.map b (wittProduct a x m) = wittProduct (b.comp a) (WittVector.map b x) m := by
  simp only [wittProduct, map_prod, map_piece, WittVector.map_coeff]

private theorem ghost_piece (x : R) {d : ℕ} (hd : d ≠ 0) :
    ghost (piece a x d) = d * expand d hd
      (rescale x (PowerSeries.map a (ghost (series p)))) := by
  have he : constantCoeff (PowerSeries.map a (series p)) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply,
      series_constant, map_one]
  rw [piece, dite_eq_right hd, ghost_expand _ _ (by
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
      he, pow_zero, one_mul]), ghost_rescale _ he, ghost_map _ (series_constant _)]

private theorem ghost_piece_pow (x : R) {i n : ℕ} (hi : i ≤ n) :
    coeff (p ^ n) (ghost (piece a x (p ^ i))) = (p : R)^i * x^(p^(n-i)) := by
  have hp := (Fact.out : p.Prime)
  have he : p ^ n = p ^ i * p ^ (n-i) := by rw [← pow_add, Nat.add_sub_of_le hi]
  rw [ghost_piece _ _ (pow_ne_zero i hp.ne_zero), coeff_natCast_mul, he, coeff_expand_mul,
    coeff_rescale, coeff_map, series_ghost _ _ (pow_ne_zero _ hp.ne_zero),
    Nat.factorization_pow_self hp, Nat.div_self (pow_pos hp.pos _), ite_eq_left rfl,
    map_one, mul_one, Nat.cast_pow]

private theorem ghost_piece_not_pow (x : R) {n : ℕ} (hn : ∀ j : ℕ, n ≠ p ^ j) (i : ℕ) :
    coeff n (ghost (piece a x (p ^ i))) = 0 := by
  by_cases h : n = 0
  · simp [h]
  rw [ghost_piece a _ (pow_ne_zero i (Fact.out : p.Prime).ne_zero), coeff_natCast_mul]
  by_cases hd : p ^ i ∣ n
  · obtain ⟨m, rfl⟩ := hd
    have hm : m ≠ 0 := right_ne_zero_of_mul h
    have he : m / p ^ m.factorization p ≠ 1 := by
      intro he
      have hd' := Nat.ordProj_dvd m p
      apply hn (i + m.factorization p)
      rw [pow_add]
      apply congrArg (p ^ i * ·)
      have hdiv := Nat.mul_div_cancel' hd'
      rw [he, mul_one] at hdiv
      exact hdiv.symm
    rw [coeff_expand_mul, coeff_rescale, coeff_map, series_ghost _ _ hm, ite_eq_right he,
      map_zero, mul_zero, mul_zero]
  · rw [coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

theorem ghost_wittProduct_pow (x : WittVector p R) (m n : ℕ) (hn : n ≤ m) :
    coeff (p ^ n) (ghost (wittProduct a x m)) = WittVector.ghostComponent n x := by
  have hp := (Fact.out : p.Prime)
  rw [wittProduct, ghost_prod _ _ (fun i => piece_constant a _ _), map_sum,
    WittVector.ghostComponent_apply, aeval_wittPolynomial]
  rw [← Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hn))]
  · apply Finset.sum_congr rfl
    intro i hi
    exact ghost_piece_pow a _ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
  intro i _ hi
  have hi' : n < i := by simp only [Finset.mem_range] at hi; omega
  have hd : ¬ p ^ i ∣ p ^ n :=
    fun hd => (not_le_of_gt (pow_right_strictMono₀ hp.one_lt hi'))
      (Nat.le_of_dvd (pow_pos hp.pos _) hd)
  rw [ghost_piece a _ (pow_ne_zero i hp.ne_zero), coeff_natCast_mul,
    coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

theorem ghost_wittProduct_not_pow (x : WittVector p R) (m n : ℕ) (hn : ∀ j : ℕ, n ≠ p ^ j) :
    coeff n (ghost (wittProduct a x m)) = 0 := by
  rw [wittProduct, ghost_prod _ _ (fun i => piece_constant a _ _), map_sum]
  exact Finset.sum_eq_zero fun i _ => ghost_piece_not_pow a _ hn i

private theorem coeff_wittProduct_add_domain [IsDomain R] [CharZero R] (x y : WittVector p R)
    (m n : ℕ) (hn : n ≤ m) : coeff n (wittProduct a (x+y) m) =
      coeff n (wittProduct a x m * wittProduct a y m) := by
  apply coeff_eq_of_ghost (wittProduct_constant a _ _) (by simp)
  intro i hi
  rw [ghost_mul (wittProduct_constant a _ _) (wittProduct_constant a _ _), map_add]
  by_cases h : ∃ j : ℕ, i = p ^ j
  · obtain ⟨j,rfl⟩ := h
    have hj : j ≤ m := le_trans (le_trans j.lt_two_pow_self.le
      (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le j)) (hi.trans hn)
    simp only [ghost_wittProduct_pow a _ m j hj, map_add]
  · push Not at h
    simp only [ghost_wittProduct_not_pow a _ m i h, add_zero]

/-- In degrees through `m`, Witt addition multiplies the finite products. -/
theorem coeff_wittProduct_add (x y : WittVector p R) (m n : ℕ) (hn : n ≤ m) :
    coeff n (wittProduct a (x+y) m) = coeff n (wittProduct a x m * wittProduct a y m) := by
  let A := MvPolynomial (Bool × ℕ) ℤ_[p]
  let U (i : Bool) : WittVector p A := WittVector.mk p fun j => MvPolynomial.X (i, j)
  let b : ℤ_[p] →+* A := MvPolynomial.C
  let e : A →+* R := MvPolynomial.eval₂Hom a fun z => (if z.1 then x else y).coeff z.2
  have eb : e.comp b = a := by ext z; exact MvPolynomial.eval₂Hom_C _ _ _
  have es (i : Bool) : WittVector.map e (U i) = if i then x else y := by
    ext j
    rw [WittVector.map_coeff]
    exact MvPolynomial.eval₂Hom_X' _ _ (i, j)
  have he := congrArg e (coeff_wittProduct_add_domain b (U true) (U false) m n hn)
  rw [← coeff_map, ← coeff_map, map_mul, map_wittProduct, map_wittProduct, map_wittProduct,
    map_add, eb, es, es] at he
  exact he

end Langlands.ArtinHasse
