import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexScalar
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneRowIntegral

/-! # Mixed affine powers in the complex wall integral -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel

open Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneMoments
open Langlands.Archimedean.ComplexUnitary
open private moment_zero_zero_chart swapRadial_div_chartRadius_pow from
  Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneRowIntegral
open _root_.MeasureTheory Finset
open scoped Real ComplexConjugate

/-- Auxiliary monomial times the polarized affine powers and the shifted radial kernel. -/
def mixed (a b : ℂ) (i p q : ℕ) (t z : ℂ) : ℂ :=
  z ^ i * (a + b * z) ^ p * (b - a * conj z) ^ q * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-t - 1)

variable (a b : ℂ)

private def coeff (q j : ℕ) : ℂ := (-a) ^ j * b ^ (q - j) * q.choose j

private theorem expansion (i q : ℕ) (t z : ℂ) :
    mixed a b i 0 q t z = ∑ j ∈ range (q+1), coeff a b q j * monomial i j (-t - 1) z := by
  rw [mixed, pow_zero, sub_eq_neg_add, ← neg_mul, add_pow, Finset.mul_sum, Finset.sum_mul]
  apply sum_congr rfl
  intro j _
  rw [mul_pow, coeff, monomial]
  ring

private theorem summable_term (i q : ℕ) {t : ℂ} (ht : (i : ℝ) + q < 2 * t.re)
    (j : ℕ) (hj : j ∈ range (q+1)) :
    Integrable (fun z => coeff a b q j * monomial i j (-t - 1) z) := by
  have h : (j : ℝ) ≤ q := by exact_mod_cast Nat.lt_succ_iff.mp (mem_range.mp hj)
  apply Integrable.const_mul
  apply integrable_monomial
  simp only [Complex.sub_re, Complex.neg_re, Complex.one_re]
  linarith

private theorem mixed_succ (i p q : ℕ) (t z : ℂ) :
    mixed a b i (p+1) q t z = a * mixed a b i p q t z + b * mixed a b (i+1) p q t z := by
  simp only [mixed, pow_succ]
  ring

theorem integrable_mixed (i p q : ℕ) {t : ℂ} (ht : (i : ℝ) + p + q < 2 * t.re) :
    Integrable (mixed a b i p q t) := by
  induction p generalizing i with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at ht
    simp_rw [funext (expansion a b i q t)]
    exact integrable_finsetSum _ (summable_term a b i q ht)
  | succ p ih =>
    rw [funext (mixed_succ a b i p q t)]
    push_cast at ht
    exact ((ih i (by linarith)).const_mul _).add ((ih (i+1) (by push_cast; linarith)).const_mul _)

private def val (i p q : ℕ) (t : ℂ) := ∫ z, mixed a b i p q t z

private theorem val_base (i q : ℕ) {t : ℂ} (ht : (i : ℝ) + q < 2 * t.re) :
    val a b i 0 q t = coeff a b q i * moment i i (-t - 1) := by
  unfold val
  simp_rw [expansion]
  rw [integral_finsetSum _ (summable_term a b i q ht), sum_eq_single i]
  · exact integral_const_mul _ _
  · intro j _ h
    rw [integral_const_mul]
    change coeff a b q j * moment i j _ = 0
    rw [moment_eq_zero_of_ne h.symm, mul_zero]
  · intro h
    have hq : q < i := by simp only [mem_range] at h; omega
    simp [coeff, Nat.choose_eq_zero_of_lt hq]

private theorem val_succ (i p q : ℕ) {t : ℂ} (ht : (i : ℝ) + (p + 1 : ℝ) + q < 2 * t.re) :
    val a b i (p+1) q t = a * val a b i p q t + b * val a b (i+1) p q t := by
  unfold val
  simp_rw [mixed_succ a b i p q t]
  rw [integral_add ((integrable_mixed a b i p q (t := t) (by linarith)).const_mul _)
    ((integrable_mixed a b (i+1) p q (t := t) (by push_cast; linarith)).const_mul _),
    integral_const_mul, integral_const_mul]

private theorem shift (i : ℕ) {t : ℂ} (ht : (i : ℝ) + 1 < t.re) :
    t * moment (i+1) (i+1) (-t - 1) = ((i : ℂ) + 1) * moment i i (-(t-1) - 1) := by
  have h₁ := moment_diag_mul_Gamma (i+1) (d := -t - 1) (by simp; linarith)
  have h₂ := moment_diag_mul_Gamma i (d := -(t-1) - 1) (by simp; linarith)
  have hr : 0 < t.re := by linarith [Nat.cast_nonneg (α := ℝ) i]
  have hi : (i : ℂ) + 1 ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [Nat.cast_nonneg (α := ℝ) i]
  rw [show -(-t - 1) = t + 1 by ring, Nat.cast_add, Nat.cast_one,
    Complex.Gamma_add_one t (ne_of_apply_ne Complex.re hr.ne'),
    Complex.Gamma_add_one _ hi, show t + 1 - (↑i + 1 : ℂ) - 1 = t - i - 1 by ring] at h₁
  rw [show -(-(t-1) - 1) = t by ring] at h₂
  apply mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hr)
  linear_combination h₁ - ((i : ℂ) + 1) * h₂

private theorem val_step (i p q : ℕ) {t : ℂ} (ht : (i : ℝ) + p + q + 2 < 2 * t.re) :
    t * val a b (i+1) p (q+1) t = -a * (q + 1 : ℂ) * val a b i p q (t-1) := by
  induction p generalizing i with
  | zero =>
    simp only [Nat.cast_zero, add_zero] at ht
    rw [val_base _ _ _ _ (by push_cast; linarith : ((i+1 : ℕ) : ℝ) + (↑(q+1 : ℕ) : ℝ) < 2 * t.re),
      val_base _ _ _ _ (by simp; linarith : (i : ℝ) + q < 2 * (t-1).re)]
    by_cases h : i ≤ q
    · have h' : (i : ℝ) ≤ q := by exact_mod_cast h
      have hc : ((q : ℂ) + 1) * q.choose i = ((q+1).choose (i+1) : ℂ) * (i + 1 : ℂ) := by
        exact_mod_cast Nat.add_one_mul_choose_eq q i
      rw [mul_left_comm t, shift i (by linarith)]
      simp only [coeff, Nat.add_sub_add_right, pow_succ]
      linear_combination -((-a : ℂ) ^ i * b ^ (q-i) * -a * moment i i (-(t-1) - 1)) * hc
    · simp [coeff, Nat.choose_eq_zero_of_lt (by omega : q < i),
        Nat.choose_eq_zero_of_lt (by omega : q+1 < i+1)]
  | succ p ih =>
    push_cast at ht
    rw [val_succ a b (i+1) p (q+1) (by push_cast; linarith),
      val_succ a b i p q (by simp; linarith)]
    linear_combination a * ih i (by linarith) + b * ih (i+1) (by push_cast; linarith)

private theorem val_no_conj (i p : ℕ) {t : ℂ} (ht : (i : ℝ) + p < 2 * t.re) :
    val a b i p 0 t = if i = 0 then a ^ p * (π / t) else 0 := by
  induction p generalizing i with
  | zero =>
    rw [val_base a b i 0 ht]
    split
    · subst i
      have hr : 0 < t.re := by simp at ht; linarith
      simpa [coeff, chartExponent] using moment_zero_zero_chart 0 hr
    · simp [coeff, Nat.choose_eq_zero_of_lt (show 0 < i by omega)]
  | succ p ih =>
    push_cast at ht
    rw [val_succ _ _ _ _ _ (by push_cast; linarith), ih i (by linarith),
      ih (i+1) (by push_cast; linarith), ite_eq_right (by omega : i+1 ≠ 0)]
    split <;> ring

set_option maxHeartbeats 600000 in
theorem integral_mixed (p q : ℕ) {t : ℂ} (ht : (p : ℝ) + q < 2 * t.re) (hn : t.im ≠ 0) :
    (∫ z, mixed a b 0 p q t z) = a ^ p * b ^ q * momentScalar p q t := by
  change val a b 0 p q t = _
  induction p generalizing q t with
  | zero =>
    rw [val_base a b 0 q ht, zero_left]
    have hr : 0 < t.re := by simp at ht; linarith [Nat.cast_nonneg (α := ℝ) q]
    have hm : moment 0 0 (-t-1) = π / t := by
      simpa [chartExponent] using moment_zero_zero_chart 0 hr
    simp [coeff, hm]
  | succ p ih =>
    cases q with
    | zero =>
      rw [val_no_conj a b 0 (p+1) (by simpa [add_comm] using ht), zero_right _ hn]
      simp
    | succ q =>
      have hn' : t ≠ 0 := fun h => hn (by simp [h])
      push_cast at ht
      have he := val_step a b 0 p q (t := t) (by simp; linarith)
      rw [val_succ a b 0 p (q+1) (by push_cast; linarith),
        ih (q+1) (by push_cast; linarith) hn, recurrence _ _ hn]
      rw [ih q (by simp; linarith) (by simpa using hn)] at he
      simp only [pow_succ]
      field_simp
      linear_combination b * he

private theorem radial_mixed (p q : ℕ) (s z : ℂ) :
    swapRadial s z * (((a + b * z) / (chartRadius z : ℂ)) ^ p *
      ((b - a * conj z) / (chartRadius z : ℂ)) ^ q) =
      mixed a b 0 p q (s + ((p : ℂ) + q) / 2) z := by
  rw [div_pow, div_pow, div_mul_div_comm, ← pow_add, mul_div_assoc',
    mul_comm (swapRadial s z), mul_div_assoc, swapRadial_div_chartRadius_pow]
  simp only [mixed, pow_zero, one_mul, chartNormSq, chartExponent, Nat.cast_add]
  congr 2
  ring

theorem integrable_radial (p q : ℕ) {s : ℂ} (hs : 0 < s.re) :
    Integrable (fun z : ℂ => swapRadial s z * (((a + b * z) / (chartRadius z : ℂ)) ^ p *
      ((b - a * conj z) / (chartRadius z : ℂ)) ^ q)) := by
  simp_rw [radial_mixed]
  exact integrable_mixed _ _ _ _ _ (by simp; linarith)

/-- Planar integral for the two normalized row entries with self-dual factor two. -/
theorem integral_radial (p q : ℕ) {s : ℂ} (hs : 0 < s.re) (hn : s.im ≠ 0) :
    2 * (∫ z : ℂ, swapRadial s z * (((a + b * z) / (chartRadius z : ℂ)) ^ p *
      ((b - a * conj z) / (chartRadius z : ℂ)) ^ q)) =
      eigenvalue p q s * (a ^ p * b ^ q) := by
  simp_rw [radial_mixed]
  rw [integral_mixed a b p q (by simp; linarith) (by simpa using hn), eigenvalue]
  ring

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall.ComplexKernel
