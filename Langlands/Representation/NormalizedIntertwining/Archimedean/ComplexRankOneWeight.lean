import Langlands.Representation.Archimedean.ComplexUnitaryCompactChart
import Langlands.Representation.Archimedean.RealBlockFourierFinite
import Langlands.Representation.Archimedean.UnitaryFinitePolynomial
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneMoments

/-! # The complex rank-one chart with fixed left circle weight -/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneMoments

set_option autoImplicit false

private theorem exists_differentiable_diagonalChartMoment_of_weight (m j w k : ℕ)
    (hm : m = 2 * j + w + 2 * k) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ u : ℂ, 0 < u.re → f u = chartRegularizer w u * moment j j (chartExponent m u) := by
  let b (u : ℂ) := u + (w : ℂ) / 2
  have hb : Differentiable ℂ b := differentiable_id.add_const _
  have hd : Differentiable ℂ (chartExponent m) :=
    (differentiable_id.neg.sub_const _).sub_const _
  refine ⟨fun u => (Real.pi : ℂ) * Complex.Gamma ((j : ℂ) + 1) *
      ((ascPochhammer ℂ k).eval (b u) * (Complex.Gamma (-chartExponent m u))⁻¹),
    (((Polynomial.differentiable _).comp hb).mul
      (Complex.differentiable_one_div_Gamma.comp hd.neg)).const_mul _, ?_⟩
  intro u hu
  have hbpos : 0 < (b u).re := by
    simp [b]
    linarith [Nat.cast_nonneg (α := ℝ) w]
  have hshift : -chartExponent m u - (j : ℂ) - 1 = b u + k := by
    have hm' : (m : ℂ) = 2 * j + w + 2 * k := by exact_mod_cast hm
    dsimp [chartExponent, b]
    rw [hm']
    ring
  have hdpos : (chartExponent m u).re + (j : ℝ) < -1 := by
    have hm' : (2 : ℝ) * (j : ℝ) ≤ m := by exact_mod_cast (show 2 * j ≤ m by omega)
    simp [chartExponent]
    linarith
  have hrec := Complex.Gamma_add_nat_div_Gamma_eq (n := k) (b u) fun a he => by
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) a]
  have hΓ := moment_diag_mul_Gamma j hdpos
  rw [hshift] at hΓ
  have hden : Complex.Gamma (-chartExponent m u) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) j])
  change _ = (Complex.Gamma (b u))⁻¹ * _
  dsimp only
  rw [← hrec, div_eq_mul_inv]
  calc
    _ = ((Real.pi : ℂ) * Complex.Gamma ((j : ℂ) + 1) *
        Complex.Gamma (b u + (k : ℂ))) *
        ((Complex.Gamma (b u))⁻¹ * (Complex.Gamma (-chartExponent m u))⁻¹) := by ring
    _ = _ := by
      rw [← hΓ]
      calc
        _ = (Complex.Gamma (-chartExponent m u) * (Complex.Gamma (-chartExponent m u))⁻¹) *
            ((Complex.Gamma (b u))⁻¹ * moment j j (chartExponent m u)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hden, one_mul]

/-- A chart moment can use a reciprocal Gamma factor indexed by `w` when its
diagonal term has residual degree `w` plus a nonnegative even integer. -/
theorem exists_differentiable_chartMoment_of_weight {m p q w : ℕ}
    (hdeg : p = q → ∃ k : ℕ, m = p + q + w + 2 * k) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      f u = chartRegularizer w u * moment p q (chartExponent m u) := by
  by_cases h : p = q
  · subst q
    obtain ⟨k, hk⟩ := hdeg rfl
    exact exists_differentiable_diagonalChartMoment_of_weight m p w k (by omega)
  · refine ⟨fun _ => 0, differentiable_const _, fun u _ => ?_⟩
    rw [moment_eq_zero_of_ne h, mul_zero]

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneMoments

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneChart

open Langlands.Archimedean.ComplexUnitary
  (chartCompact chartCompact_val chartRadius chartNormSq swapRadial)
open Langlands.Archimedean.UnitaryFinitePolynomial (coordValue)
open Langlands.Archimedean.RealBlockFourierFinite
open ComplexRankOneMoments

set_option autoImplicit false

private theorem expMode_conj (k : ℤ) (θ : ℝ) :
    (starRingEnd ℂ) (expMode k θ) = expMode (-k) θ := by
  rw [expMode, ← Complex.exp_conj, expMode]
  congr 1
  push_cast
  simp [map_mul, mul_neg, neg_mul]

set_option maxHeartbeats 500000 in
/-- The diagonal circle in `SU(2)`, parameterized by the angle in radians. -/
def diagonalCircle (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨Matrix.diagonal ![expMode 1 θ, expMode (-1) θ], by
    have hmode (k : ℤ) : star (expMode k θ) * expMode k θ = 1 := by
      change (starRingEnd ℂ) (expMode k θ) * expMode k θ = 1
      rw [expMode_conj, ← Pi.mul_apply, expMode_add, neg_add_cancel, expMode_zero_left]
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i
    · change expMode 1 θ * star (expMode 1 θ) = 1
      exact (mul_comm _ _).trans (hmode 1)
    · change expMode (-1) θ * star (expMode (-1) θ) = 1
      exact (mul_comm _ _).trans (hmode (-1))⟩

@[simp] theorem diagonalCircle_zero : diagonalCircle 0 = 1 := by
  apply Subtype.ext
  change Matrix.diagonal ![expMode 1 0, expMode (-1) 0] = 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expMode]

private abbrev CircleCoordinate := (Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)

private theorem exists_coordinate_expansion (a : CircleCoordinate) :
    ∃ (c : ℂ) (p q b e : ℕ), p + q + b + e = 1 ∧ ∀ z θ,
      coordValue (diagonalCircle θ * chartCompact z) a =
        expMode ((q : ℤ) + b - p - e) θ *
          (c * z ^ p * (starRingEnd ℂ z) ^ q / (chartRadius z : ℂ)) := by
  rcases a with ⟨i, j⟩ | ⟨i, j⟩ <;> fin_cases i <;> fin_cases j
  · refine ⟨1, 0, 1, 0, 0, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_zero]
  · refine ⟨-1, 0, 0, 1, 0, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨1, 0, 0, 0, 1, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_zero, Matrix.cons_val_one]
  · refine ⟨1, 1, 0, 0, 0, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_one]
  · refine ⟨1, 1, 0, 0, 0, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_zero, expMode_conj]
  · refine ⟨-1, 0, 0, 0, 1, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, expMode_conj]
  · refine ⟨1, 0, 0, 1, 0, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_zero, Matrix.cons_val_one, expMode_conj]
  · refine ⟨1, 0, 1, 0, 0, by decide, fun z θ => ?_⟩
    norm_num [coordValue, diagonalCircle, Matrix.diagonal_mul, chartCompact_val,
      Matrix.cons_val_one, expMode_conj]

private theorem expMode_pow (k : ℤ) (n : ℕ) (θ : ℝ) :
    expMode k θ ^ n = expMode (k * (n : ℤ)) θ := by
  rw [expMode, expMode, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private theorem prod_expMode {α : Type*} (T : Finset α) (w : α → ℤ) (θ : ℝ) :
    ∏ a ∈ T, expMode (w a) θ = expMode (∑ a ∈ T, w a) θ := by
  unfold expMode
  rw [← Complex.exp_sum]
  simp [Finset.sum_mul]

private theorem sum_filter_eq_of_weight {α : Type*} (T : Finset α) (A : α → ℂ)
    (w : α → ℤ) (ℓ : ℤ) (v : ℂ)
    (h : ∀ θ, ∑ a ∈ T, A a * expMode (w a) θ = v * expMode ℓ θ) :
    ∑ a ∈ T.filter (fun a => w a = ℓ), A a = v := by
  let F (θ : ℝ) := ∑ a ∈ T, A a * expMode (w a) θ
  have hCoeff : coeff ℓ F =
      ∑ a ∈ T, A a * (if w a = ℓ then 2 * (Real.pi : ℂ) else 0) := by
    unfold coeff F
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [intervalIntegral.integral_const_mul]
      apply Finset.sum_congr rfl
      intro a _
      exact congrArg (A a * ·) (by
        simpa only [coeff, mul_assoc] using coeff_expMode ℓ (w a))
    · intro a _
      apply Continuous.intervalIntegrable
      unfold expMode
      fun_prop
  have he : F = v • expMode ℓ := funext h
  rw [he, coeff_smul, coeff_expMode, ite_eq_left rfl] at hCoeff
  simp_rw [mul_ite, mul_zero] at hCoeff
  rw [← Finset.sum_filter, ← Finset.sum_mul] at hCoeff
  have hπ : (2 * (Real.pi : ℂ)) ≠ 0 :=
    mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact (mul_right_cancel₀ hπ hCoeff).symm

private theorem swapRadial_div_chartRadius (m : ℕ) (u z : ℂ) :
    swapRadial u z / (chartRadius z : ℂ) ^ m =
      ((chartNormSq z : ℝ) : ℂ) ^ chartExponent m u := by
  have hz : 0 < chartNormSq z := by unfold chartNormSq; positivity
  have hb : ((chartNormSq z : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hz.ne'
  have hpow : (chartRadius z : ℂ) ^ m =
      ((chartNormSq z : ℝ) : ℂ) ^ ((m : ℂ) / 2) := by
    rw [← Complex.ofReal_pow, chartRadius, ← Real.rpow_natCast,
      ← Real.rpow_div_two_eq_sqrt _ hz.le, Complex.ofReal_cpow hz.le]
    push_cast
    rfl
  have hr : swapRadial u z = ((chartNormSq z : ℝ) : ℂ) ^ (-u - 1) := by
    rw [swapRadial, Complex.cpow_def_of_ne_zero hb, ← Complex.ofReal_log hz.le, mul_comm]
  rw [hpow, hr, div_eq_mul_inv, ← Complex.cpow_neg, ← Complex.cpow_add _ _ hb]
  congr 1

set_option maxHeartbeats 600000 in
private theorem exists_chartExpansion_of_weight (P : MvPolynomial CircleCoordinate ℂ) (ℓ : ℤ)
    (hP : ∀ (z : ℂ) (θ : ℝ),
      MvPolynomial.eval (coordValue (diagonalCircle θ * chartCompact z)) P =
        expMode ℓ θ * MvPolynomial.eval (coordValue (chartCompact z)) P) :
    ∃ (terms : Finset (CircleCoordinate →₀ ℕ)) (c : (CircleCoordinate →₀ ℕ) → ℂ)
      (m p q : (CircleCoordinate →₀ ℕ) → ℕ),
      (∀ d ∈ terms, p d + q d ≤ m d) ∧
      (∀ d ∈ terms, p d = q d → ∃ k : ℕ, m d = p d + q d + ℓ.natAbs + 2 * k) ∧
      ∀ u z : ℂ, swapRadial u z * MvPolynomial.eval (coordValue (chartCompact z)) P =
        ∑ d ∈ terms, c d * monomial (p d) (q d) (chartExponent (m d) u) z := by
  classical
  choose c p q b e hdegree hcoord using exists_coordinate_expansion
  let m (d : CircleCoordinate →₀ ℕ) := ∑ a, d a
  let p' (d : CircleCoordinate →₀ ℕ) := ∑ a, p a * d a
  let q' (d : CircleCoordinate →₀ ℕ) := ∑ a, q a * d a
  let b' (d : CircleCoordinate →₀ ℕ) := ∑ a, b a * d a
  let e' (d : CircleCoordinate →₀ ℕ) := ∑ a, e a * d a
  let w (d : CircleCoordinate →₀ ℕ) : ℤ := (q' d : ℤ) + (b' d : ℤ) - (p' d : ℤ) - (e' d : ℤ)
  let c' (d : CircleCoordinate →₀ ℕ) := P.coeff d * ∏ a, c a ^ d a
  let T := P.support.filter fun d => w d = ℓ
  have hparts (d : CircleCoordinate →₀ ℕ) : m d = p' d + q' d + b' d + e' d := by
    dsimp only [m, p', q', b', e']
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => by
      rw [← add_mul, ← add_mul, ← add_mul, hdegree a, one_mul]
  refine ⟨T, c', m, p', q', ?_, ?_, ?_⟩
  · intro d _
    have h := hparts d
    omega
  · intro d hd hpq
    have hw : w d = ℓ := (Finset.mem_filter.mp hd).2
    have hdiff : ℓ = (b' d : ℤ) - (e' d : ℤ) := by
      rw [← hw]
      dsimp only [w]
      rw [hpq]
      ring
    refine ⟨min (b' d) (e' d), ?_⟩
    rw [hdiff]
    have h := hparts d
    omega
  intro u z
  let A (d : CircleCoordinate →₀ ℕ) := P.coeff d *
    ∏ a, (c a * z ^ p a * (starRingEnd ℂ z) ^ q a / (chartRadius z : ℂ)) ^ d a
  have hweight (d : CircleCoordinate →₀ ℕ) (θ : ℝ) :
      (∏ a, expMode ((q a : ℤ) + b a - p a - e a) θ ^ d a) = expMode (w d) θ := by
    simp_rw [expMode_pow, prod_expMode]
    congr 1
    dsimp only [w, p', q', b', e']
    push_cast
    simp only [sub_mul, add_mul, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hexpand (θ : ℝ) :
      MvPolynomial.eval (coordValue (diagonalCircle θ * chartCompact z)) P =
        ∑ d ∈ P.support, A d * expMode (w d) θ := by
    rw [MvPolynomial.eval_eq']
    apply Finset.sum_congr rfl
    intro d _
    simp_rw [hcoord, mul_pow, Finset.prod_mul_distrib]
    rw [hweight]
    unfold A
    ring
  have hsum : ∑ d ∈ T, A d = MvPolynomial.eval (coordValue (chartCompact z)) P :=
    sum_filter_eq_of_weight P.support A w ℓ _ fun θ => by
      rw [← hexpand, hP z θ, mul_comm]
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  simp only [A, div_pow, mul_pow, Finset.prod_div_distrib, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]
  rw [monomial, ← show chartNormSq z = 1 + ‖z‖ ^ 2 from rfl, ← swapRadial_div_chartRadius]
  dsimp only [m, p', q', c']
  simp_rw [← pow_mul, Finset.prod_pow_eq_pow_sum]
  ring

/-- The left diagonal circle weight determines the reciprocal Gamma factor
that continues the integral of a compact polynomial on the complex chart. -/
theorem exists_differentiable_compactChartIntegral_of_weight
    (P : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℂ) (ℓ : ℤ)
    (hP : ∀ (z : ℂ) (θ : ℝ),
      MvPolynomial.eval (coordValue (diagonalCircle θ * chartCompact z)) P =
        expMode ℓ θ * MvPolynomial.eval (coordValue (chartCompact z)) P) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun z : ℂ =>
        swapRadial u z * MvPolynomial.eval (coordValue (chartCompact z)) P
      Integrable integrand ∧ F u = chartRegularizer ℓ.natAbs u * ∫ z, integrand z := by
  obtain ⟨terms, c, m, p, q, hdeg, hw, hchart⟩ :=
    exists_chartExpansion_of_weight P ℓ hP
  have hm (d : terms) := exists_differentiable_chartMoment_of_weight (hw d d.property)
  choose f hf he using hm
  refine ⟨fun u => ∑ d : terms, c d * f d u,
    Differentiable.fun_sum (fun d _ => (hf d).const_mul (c d)), fun u hu => ?_⟩
  have hi (d : terms) : Integrable (fun z =>
      c d * monomial (p d) (q d) (chartExponent (m d) u) z) :=
    (integrable_chartMonomial (hdeg d d.property) hu).const_mul _
  dsimp only
  simp_rw [hchart, ← Finset.sum_coe_sort terms]
  refine ⟨integrable_finsetSum _ (fun d _ => hi d), ?_⟩
  rw [integral_finsetSum _ (fun d _ => hi d), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [he d u hu, moment, integral_const_mul]
  ring

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneChart
