import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.Binomial
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # The logarithmic derivative of the Artin–Hasse exponential -/

noncomputable section

namespace Langlands.ArtinHasse

open PowerSeries

variable {R S : Type*} [CommRing R] [CommRing S]

/-- The logarithmic derivative multiplied by the variable, for series
with constant coefficient one. -/
def ghost (f : R⟦X⟧) : R⟦X⟧ := X * derivative f * invOfUnit f 1

private theorem coeff_euler (f : R⟦X⟧) (n : ℕ) :
    coeff n (X * derivative f) = n * coeff n f := by
  cases n with
  | zero => simp
  | succ n => rw [coeff_succ_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

@[simp] theorem ghost_zero (f : R⟦X⟧) : coeff 0 (ghost f) = 0 := by
  simp [ghost, coeff_zero_eq_constantCoeff_apply]

@[simp] theorem ghost_one : ghost (1 : R⟦X⟧) = 0 := by simp [ghost]

theorem ghost_mul_self {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    ghost f * f = X * derivative f := by
  rw [ghost, mul_assoc, invOfUnit_mul _ 1 hf, mul_one]

private theorem ghost_eq_of_mul {f g : R⟦X⟧} (hf : constantCoeff f = 1)
    (h : g * f = X * derivative f) : ghost f = g := by
  rw [ghost, ← h, mul_assoc, mul_invOfUnit _ 1 hf, mul_one]

theorem ghost_mul {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) :
    ghost (f * g) = ghost f + ghost g := by
  apply ghost_eq_of_mul (by rw [map_mul, hf, hg, one_mul])
  rw [add_mul, ← mul_assoc, ghost_mul_self hf, mul_comm f g, ← mul_assoc, ghost_mul_self hg,
    Derivation.leibniz, smul_eq_mul, smul_eq_mul]
  ring

theorem ghost_prod {ι : Type*} (s : Finset ι) (f : ι → R⟦X⟧)
    (hf : ∀ i, constantCoeff (f i) = 1) :
    ghost (∏ i ∈ s, f i) = ∑ i ∈ s, ghost (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi, ghost_mul (hf i) (by simp [hf]), ih]

theorem ghost_map (a : R →+* S) {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    ghost (PowerSeries.map a f) = PowerSeries.map a (ghost f) := by
  apply ghost_eq_of_mul (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_map,
    coeff_zero_eq_constantCoeff_apply, hf, map_one])
  rw [← map_mul, ghost_mul_self hf]
  ext n
  rw [coeff_map, coeff_euler, coeff_euler, coeff_map, map_mul, map_natCast]

theorem ghost_rescale (a : R) {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    ghost (rescale a f) = rescale a (ghost f) := by
  apply ghost_eq_of_mul (by rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale,
    coeff_zero_eq_constantCoeff_apply, hf, pow_zero, one_mul])
  rw [← map_mul, ghost_mul_self hf]
  ext n
  rw [coeff_rescale, coeff_euler, coeff_euler, coeff_rescale, mul_left_comm]

theorem ghost_expand (d : ℕ) (hd : d ≠ 0) {f : R⟦X⟧} (hf : constantCoeff f = 1) :
    ghost (expand d hd f) = d * expand d hd (ghost f) := by
  apply ghost_eq_of_mul (by rw [constantCoeff_expand, hf])
  rw [mul_assoc, ← map_mul, ghost_mul_self hf]
  ext n
  rw [coeff_natCast_mul, coeff_euler]
  by_cases h : d ∣ n
  · obtain ⟨m, rfl⟩ := h
    rw [coeff_expand_mul, coeff_expand_mul, coeff_euler, Nat.cast_mul, mul_assoc]
  · rw [coeff_expand_of_not_dvd _ _ _ h, coeff_expand_of_not_dvd _ _ _ h, mul_zero, mul_zero]

/-- In a torsion-free domain, the ghost coefficients through a given degree
recover the corresponding coefficients of a normalized series. -/
theorem coeff_eq_of_ghost [IsDomain R] [CharZero R] {f g : R⟦X⟧}
    (hf : constantCoeff f = 1) (hg : constantCoeff g = 1) (n : ℕ)
    (h : ∀ i ≤ n, coeff i (ghost f) = coeff i (ghost g)) : coeff n f = coeff n g := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · rw [hn, coeff_zero_eq_constantCoeff_apply, coeff_zero_eq_constantCoeff_apply, hf, hg]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hn : (n : R) ≠ 0)
    rw [← coeff_euler, ← coeff_euler, ← ghost_mul_self hf, ← ghost_mul_self hg,
      coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    rintro ⟨i,j⟩ hij
    have he := Finset.mem_antidiagonal.mp hij
    change i + j = n at he
    change coeff i (ghost f) * coeff j f = coeff i (ghost g) * coeff j g
    by_cases hi : i = 0
    · simp [hi]
    rw [h i (by omega), ih j (by omega) (fun l hl => h _ (by omega))]

section Binomial

variable [BinomialRing R] [CharZero R] [IsDomain R]

private theorem choose_rec (a : R) (n : ℕ) :
    ((n : R) + 1) * Ring.choose a (n + 1) = (a - n) * Ring.choose a n := by
  have h := Ring.descPochhammer_eq_factorial_smul_choose a (n + 1)
  rw [descPochhammer_succ_right, Polynomial.smeval_mul,
    Ring.descPochhammer_eq_factorial_smul_choose, Polynomial.smeval_sub,
    Polynomial.smeval_X, Polynomial.smeval_natCast, Nat.factorial_succ] at h
  simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_succ, pow_one, pow_zero, mul_one] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) : (n.factorial : R) ≠ 0)
  linear_combination -h

private theorem ghost_binom_mul (a : R) :
    ghost (binomialSeries R a) * (1 + X) = C a * X := by
  have hf : constantCoeff (binomialSeries R a) = 1 := binomialSeries_constantCoeff a
  apply (isUnit_iff_constantCoeff.mpr (hf.symm ▸ isUnit_one)).mul_left_inj.mp
  rw [mul_right_comm, ghost_mul_self hf, mul_add, mul_one, mul_right_comm (C a)]
  ext n
  cases n with
  | zero => simp [coeff_zero_eq_constantCoeff_apply]
  | succ n =>
    rw [map_add, coeff_succ_mul_X, coeff_succ_mul_X, coeff_C_mul, coeff_euler, coeff_euler,
      binomialSeries_coeff, binomialSeries_coeff, smul_eq_mul, smul_eq_mul, mul_one, mul_one,
      Nat.cast_succ, choose_rec]
    ring

omit [CharZero R] [IsDomain R] in
private theorem const_binom_neg (a : R) :
    constantCoeff (rescale (-1 : R) (binomialSeries R a)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, coeff_zero_eq_constantCoeff_apply,
    binomialSeries_constantCoeff, pow_zero, one_mul]

private theorem ghost_binom (a : R) (n : ℕ) :
    coeff (n + 1) (ghost (rescale (-1 : R) (binomialSeries R a))) = -a := by
  have hC : rescale (-1 : R) (C a) = C a := by
    ext i
    rw [coeff_rescale, coeff_C]
    split_ifs with h <;> simp [*]
  have h := congrArg (rescale (-1 : R)) (ghost_binom_mul a)
  rw [map_mul, ← ghost_rescale _ (binomialSeries_constantCoeff _), map_add, map_one, rescale_X,
    map_mul, rescale_X, hC, map_neg, map_one, neg_one_mul, mul_neg, mul_add, mul_one,
    mul_neg] at h
  induction n with
  | zero =>
    have he := congrArg (coeff (R := R) (0+1)) h
    rw [map_add, map_neg, coeff_succ_mul_X, ghost_zero, neg_zero, add_zero, map_neg,
      coeff_succ_mul_X, coeff_zero_eq_constantCoeff_apply, constantCoeff_C] at he
    exact he
  | succ n ih =>
    have he := congrArg (coeff (R := R) (n + 1 + 1)) h
    rw [map_add, map_neg, coeff_succ_mul_X, ih, map_neg, coeff_succ_mul_X, coeff_C,
      ite_eq_right (Nat.succ_ne_zero _), neg_zero] at he
    rw [← sub_eq_add_neg] at he
    exact sub_eq_zero.mp he

end Binomial

open ArithmeticFunction

variable (p : ℕ) [Fact p.Prime]

private def factor (d : ℕ) : PowerSeries ℤ_[p] :=
  if h : p ∣ d then 1 else
    expand d (fun hd => h (hd ▸ dvd_zero p)) (rescale (-1)
      (binomialSeries ℤ_[p] (-(Ring.inverse (d : ℤ_[p]) * (moebius d : ℤ_[p])))))

private theorem factor_constant (d : ℕ) : constantCoeff (factor p d) = 1 := by
  unfold factor
  split
  · exact map_one _
  · rw [constantCoeff_expand, const_binom_neg]

private theorem factor_ghost (d n : ℕ) (hn : n ≠ 0) :
    coeff n (ghost (factor p d)) =
      if d ∣ n / p ^ n.factorization p then (moebius d : ℤ_[p]) else 0 := by
  have hp := (Fact.out : p.Prime)
  unfold factor
  split <;> rename_i h
  · rw [ite_eq_right (fun hd => Nat.not_dvd_ordCompl hp hn (h.trans hd)), ghost_one, _root_.map_zero]
  · rw [ghost_expand _ _ (const_binom_neg _), coeff_natCast_mul]
    by_cases hd : d ∣ n
    · rw [ite_eq_left (Nat.dvd_ordCompl_of_dvd_not_dvd hd h)]
      obtain ⟨m, hm⟩ := hd
      have hm0 : m ≠ 0 := fun h0 => hn (by rw [hm, h0, mul_zero])
      have hu : IsUnit (d : ℤ_[p]) := PadicInt.isUnit_iff.mpr
        (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr h))
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm0
      rw [hm, coeff_expand_mul, ghost_binom, neg_neg, ← mul_assoc, Ring.mul_inverse_cancel _ hu,
        one_mul]
    · rw [ite_eq_right (fun hd' => hd (hd'.trans (Nat.ordCompl_dvd n p))),
        coeff_expand_of_not_dvd _ _ _ hd, mul_zero]

/-- The Euler product through denominators `N`. -/
def partialSeries (N : ℕ) : PowerSeries ℤ_[p] :=
  ∏ d ∈ Finset.range (N + 1), factor p d

@[simp] theorem partialSeries_constant (N : ℕ) : constantCoeff (partialSeries p N) = 1 := by
  simp [partialSeries, factor_constant]

/-- The Euler product has logarithmic derivative supported on powers of `p`
through the cutoff degree. -/
theorem partialSeries_ghost (N n : ℕ) (hn : n ≠ 0) (hnN : n ≤ N) :
    coeff n (ghost (partialSeries p N)) = if n / p ^ n.factorization p = 1 then 1 else 0 := by
  let m := n / p ^ n.factorization p
  have hm : m ≠ 0 := (Nat.ordCompl_pos p hn).ne'
  have he : (Finset.range (N + 1)).filter (· ∣ m) = m.divisors := by
    ext d
    rw [Finset.mem_filter, Finset.mem_range, Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2, hm⟩, fun h => ⟨Nat.lt_succ_iff.mpr
      ((Nat.le_of_dvd (Nat.pos_of_ne_zero hm) h.1).trans ((Nat.div_le_self _ _).trans hnN)), h.1⟩⟩
  unfold partialSeries
  rw [ghost_prod _ _ (factor_constant p), map_sum]
  simp_rw [factor_ghost p _ n hn]
  rw [← Finset.sum_filter, he, ← Int.cast_sum, ← coe_zeta_mul_apply, coe_zeta_mul_moebius,
    one_apply, apply_ite (Int.cast : ℤ → ℤ_[p]), Int.cast_one, Int.cast_zero]

/-- The Artin–Hasse exponential, coefficientwise over the p-adic integers. -/
def series : PowerSeries ℤ_[p] := mk fun n => coeff n (partialSeries p n)

theorem coeff_series (N n : ℕ) (hnN : n ≤ N) :
    coeff n (series p) = coeff n (partialSeries p N) := by
  rw [series, coeff_mk]
  apply coeff_eq_of_ghost (partialSeries_constant _ _) (partialSeries_constant _ _)
  intro i hi
  by_cases h : i = 0
  · simp [h]
  rw [partialSeries_ghost _ _ _ h hi, partialSeries_ghost _ _ _ h (hi.trans hnN)]

@[simp] theorem series_constant : constantCoeff (series p) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_series p 0 0 le_rfl,
    coeff_zero_eq_constantCoeff_apply, partialSeries_constant]

/-- Ghost coordinates up to a degree depend only on the same initial segment. -/
theorem ghost_congr {f g : R⟦X⟧} (hf : constantCoeff f = 1) (hg : constantCoeff g = 1)
    (n : ℕ) (h : ∀ i ≤ n, coeff i f = coeff i g) : coeff n (ghost f) = coeff n (ghost g) := by
  have hmul (a b c : R⟦X⟧) (hab : ∀ i ≤ n, coeff i a = coeff i b) (j : ℕ) (hj : j ≤ n) :
      coeff j (a * c) = coeff j (b * c) := by
    rw [coeff_mul, coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have he := Finset.mem_antidiagonal.mp hx
    rw [hab x.1 (by omega)]
  have he : ∀ i ≤ n, coeff i (ghost f * f) = coeff i (ghost g * f) := by
    intro i hi
    rw [mul_comm (ghost g), hmul _ _ _ h i hi, mul_comm g, ghost_mul_self hf, ghost_mul_self hg,
      coeff_euler, coeff_euler, h i hi]
  have e := hmul _ _ (invOfUnit f 1) he n le_rfl
  rwa [mul_assoc, mul_assoc (ghost g), mul_invOfUnit _ _ hf, mul_one, mul_one] at e

/-- The nonzero ghost indices are precisely the powers of `p`, with value one. -/
theorem series_ghost (n : ℕ) (hn : n ≠ 0) :
    coeff n (ghost (series p)) = if n / p ^ n.factorization p = 1 then 1 else 0 := by
  rw [ghost_congr (series_constant p) (partialSeries_constant p n) n (coeff_series p n),
    partialSeries_ghost _ _ _ hn le_rfl]

@[simp] theorem series_linear : coeff 1 (series p) = 1 := by
  have h := congrArg (coeff (R := ℤ_[p]) 1) (ghost_mul_self (series_constant p))
  rw [coeff_euler, coeff_one_mul, series_ghost p 1 one_ne_zero] at h
  have h0 := ghost_zero (series p)
  rw [coeff_zero_eq_constantCoeff_apply] at h0
  simpa [h0] using h.symm

end Langlands.ArtinHasse
