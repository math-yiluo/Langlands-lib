import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneWeight

/-! # Row powers in the complex rank-one integral -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean.ComplexUnitary
open ComplexRankOneMoments

private theorem swapRadial_div_chartRadius_pow (m : ℕ) (u z : ℂ) :
    swapRadial u z / (chartRadius z : ℂ) ^ m =
      ((chartNormSq z : ℝ) : ℂ) ^ chartExponent m u := by
  have hz : 0 < chartNormSq z := by unfold chartNormSq; positivity
  have hb : (chartNormSq z : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hpow : (chartRadius z : ℂ) ^ m =
      (chartNormSq z : ℂ) ^ ((m : ℂ) / 2) := by
    rw [← Complex.ofReal_pow, chartRadius, ← Real.rpow_natCast,
      ← Real.rpow_div_two_eq_sqrt _ hz.le, Complex.ofReal_cpow hz.le]
    push_cast
    rfl
  have hr : swapRadial u z = (chartNormSq z : ℂ) ^ (-u - 1) := by
    rw [swapRadial, Complex.cpow_def_of_ne_zero hb, ← Complex.ofReal_log hz.le, mul_comm]
  rw [hpow, hr, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hb]
  congr 1

private theorem moment_zero_zero_chart (m : ℕ) {u : ℂ} (hu : 0 < u.re) :
    moment 0 0 (chartExponent m u) = (Real.pi : ℂ) / (u + (m : ℂ) / 2) := by
  let w := u + (m : ℂ) / 2
  have hw : 0 < w.re := by
    simp only [w, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hw₀ : w ≠ 0 := by
    intro hw₀
    rw [hw₀, Complex.zero_re] at hw
    exact (lt_irrefl _ hw)
  have hd : (chartExponent m u).re + (0 : ℕ) < -1 := by
    have h : chartExponent m u = -w - 1 := by unfold chartExponent w; ring
    rw [h]
    simp only [Complex.sub_re, Complex.neg_re, Complex.one_re, Nat.cast_zero, add_zero]
    linarith
  have h := moment_diag_mul_Gamma 0 hd
  rw [show -chartExponent m u = w + 1 by unfold chartExponent w; ring] at h
  simp only [Nat.cast_zero, zero_add, sub_zero, add_sub_cancel_right,
    Complex.Gamma_one, mul_one, Complex.Gamma_add_one w hw₀] at h
  apply (eq_div_iff hw₀).2
  apply mul_right_cancel₀ (Complex.Gamma_ne_zero_of_re_pos hw)
  simpa only [mul_assoc] using h

private theorem integral_affine_pow (conj : Bool) (m : ℕ) (a b : ℂ) {u : ℂ}
    (hu : 0 < u.re) :
    (∫ z : ℂ, (a + b * (if conj then starRingEnd ℂ z else z)) ^ m *
      (chartNormSq z : ℂ) ^ chartExponent m u) =
      a ^ m * ((Real.pi : ℂ) / (u + (m : ℂ) / 2)) := by
  let p (l : ℕ) := if conj then 0 else l
  let q (l : ℕ) := if conj then l else 0
  let f (l : ℕ) := monomial (p l) (q l) (chartExponent m u)
  let c (l : ℕ) := b ^ l * a ^ (m - l) * (m.choose l : ℂ)
  have hf (l : ℕ) (z : ℂ) :
      f l z = (if conj then starRingEnd ℂ z else z) ^ l *
        (chartNormSq z : ℂ) ^ chartExponent m u := by
    cases conj <;> simp [f, monomial, p, q, chartNormSq]
  have hInt (l : ℕ) (hl : l ∈ Finset.range (m + 1)) :
      Integrable (fun z => c l * f l z) := by
    have hlm : l ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
    have hdeg : p l + q l ≤ m := by cases conj <;> simpa [p, q] using hlm
    exact (integrable_chartMonomial hdeg hu).const_mul _
  have hexpand (z : ℂ) :
      (a + b * (if conj then starRingEnd ℂ z else z)) ^ m *
        (chartNormSq z : ℂ) ^ chartExponent m u =
        ∑ l ∈ Finset.range (m + 1), c l * f l z := by
    rw [add_comm a, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro l _
    rw [hf, mul_pow]
    unfold c
    ring
  simp_rw [hexpand]
  rw [integral_finsetSum _ hInt, Finset.sum_eq_single 0]
  · rw [integral_const_mul]
    have hp : p 0 = 0 := by simp [p]
    have hq : q 0 = 0 := by simp [q]
    change c 0 * moment (p 0) (q 0) _ = _
    rw [hp, hq, moment_zero_zero_chart m hu]
    simp [c]
  · intro l _ hl
    rw [integral_const_mul]
    have hpq : p l ≠ q l := by
      cases conj
      · simpa [p, q] using hl
      · simpa [p, q] using hl.symm
    change c l * moment (p l) (q l) _ = 0
    rw [moment_eq_zero_of_ne hpq, mul_zero]
  · simp

/-- In the right half-plane, the signed compact chart sends the two row powers to the
opposite row powers. The upper row contributes one minus sign per factor. -/
def ComplexRankOneRowIntegralStatement : Prop :=
  ∀ (m : ℕ) {u : ℂ}, 0 < u.re → ∀ (g : Matrix (Fin 2) (Fin 2) ℂ) (r c : Fin 2),
    (∫ z : ℂ, swapRadial u z * ((chartCompact z : Matrix (Fin 2) (Fin 2) ℂ) * g) r c ^ m) =
      ((Real.pi : ℂ) / (u + (m : ℂ) / 2)) *
        (if r = 0 then -g 1 c else g 0 c) ^ m

theorem integral_swapRadial_mul_chartCompact_row_pow : ComplexRankOneRowIntegralStatement := by
  intro m u hu g r c
  let a := if r = 0 then -g 1 c else g 0 c
  let b := if r = 0 then g 0 c else g 1 c
  let v (z : ℂ) := if decide (r = 0) then starRingEnd ℂ z else z
  have hchart (z : ℂ) :
      ((chartCompact z : Matrix (Fin 2) (Fin 2) ℂ) * g) r c =
        (a + b * v z) / (chartRadius z : ℂ) := by
    rw [Matrix.mul_apply, Fin.sum_univ_two, chartCompact_val]
    fin_cases r
    · change (starRingEnd ℂ z / (chartRadius z : ℂ)) * g 0 c +
        (-1 / (chartRadius z : ℂ)) * g 1 c =
          (-g 1 c + g 0 c * starRingEnd ℂ z) / (chartRadius z : ℂ)
      ring
    · change (1 / (chartRadius z : ℂ)) * g 0 c + (z / (chartRadius z : ℂ)) * g 1 c =
        (g 0 c + g 1 c * z) / (chartRadius z : ℂ)
      ring
  calc
    _ = ∫ z : ℂ, (a + b * v z) ^ m * (chartNormSq z : ℂ) ^ chartExponent m u := by
      apply integral_congr_ae
      filter_upwards with z
      rw [hchart, div_pow, ← mul_div_assoc, mul_comm (swapRadial u z), mul_div_assoc,
        swapRadial_div_chartRadius_pow]
    _ = a ^ m * ((Real.pi : ℂ) / (u + (m : ℂ) / 2)) :=
      integral_affine_pow (decide (r = 0)) m a b hu
    _ = _ := mul_comm _ _

end Langlands.NormalizedIntertwining.Archimedean
