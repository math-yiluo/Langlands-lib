import Langlands.Representation.Archimedean.PartialSqIntegral
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Real rank-one moments

See the companion Markdown file.
-/

noncomputable section

open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneMoments

set_option autoImplicit false

open Langlands.Archimedean.PartialSqIntegral

/-- The monomial of degree `p` in the real rank-one chart with exponent `d`. -/
def monomial (p : ℕ) (d : ℂ) (y : ℝ) : ℂ :=
  (y : ℂ) ^ p * ((1 + y ^ 2 : ℝ) : ℂ) ^ d

/-- The `p`th moment of the real rank-one chart with exponent `d`. -/
def moment (p : ℕ) (d : ℂ) : ℂ := ∫ y, monomial p d y

theorem integrable_monomial (p : ℕ) {d : ℂ} (hd : d.re + (p : ℝ) / 2 < -1 / 2) :
    Integrable (monomial p d) := by
  have hpos (y : ℝ) : 0 < 1 + y ^ 2 := by positivity
  have hc : Continuous (monomial p d) :=
    (Complex.continuous_ofReal.pow p).mul
      (continuous_ofReal_cpow (continuous_const.add (continuous_id.pow 2)) hpos d)
  let e : ℂ := d + (p : ℂ) / 2
  have hre : e.re = d.re + (p : ℝ) / 2 := by simp [e]
  refine (integrable_one_add_sq_cpow (d := e) (hre ▸ hd)).norm.mono' hc.aestronglyMeasurable
    (ae_of_all _ fun y => ?_)
  rw [monomial, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_cpow_eq_rpow_re_of_pos (hpos y), Complex.norm_cpow_eq_rpow_re_of_pos (hpos y),
    hre, add_comm d.re, Real.rpow_add (hpos y)]
  gcongr
  have hs : |y| ≤ Real.sqrt (1 + y ^ 2) := by
    rw [← Real.sqrt_sq_eq_abs y]
    exact Real.sqrt_le_sqrt (by linarith)
  calc
    |y| ^ p ≤ Real.sqrt (1 + y ^ 2) ^ p := pow_le_pow_left₀ (abs_nonneg _) hs _
    _ = (1 + y ^ 2) ^ ((p : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hpos y).le]
      congr 1
      ring

private theorem monomial_add_two (p : ℕ) (d : ℂ) (y : ℝ) :
    monomial (p + 2) d y = monomial p (d + 1) y - monomial p d y := by
  have h : ((1 + y ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  unfold monomial
  rw [pow_add, Complex.cpow_add d 1 h, Complex.cpow_one]
  push_cast
  ring

/-- The even moments satisfy the same Gamma identity as the zeroth moment, with shifted
arguments. -/
theorem moment_even_mul_Gamma (j : ℕ) {d : ℂ} (hd : d.re + (j : ℝ) < -1 / 2) :
    moment (2 * j) d * Complex.Gamma (-d) =
      Complex.Gamma ((j : ℂ) + 1 / 2) * Complex.Gamma (-d - j - 1 / 2) := by
  induction j generalizing d with
  | zero =>
    rw [show (2 * 0 : ℕ) = 0 by rfl]
    simpa [moment, monomial, lineIntegral, -one_div, Complex.Gamma_one_half_eq,
      ← ofReal_sqrt_eq_cpow Real.pi_pos.le] using lineIntegral_mul_Gamma (by simpa using hd)
  | succ j ih =>
    simp only [Nat.cast_succ] at hd
    have hd₁ : (d + 1).re + (j : ℝ) < -1 / 2 := by
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hd₀ : d.re + (j : ℝ) < -1 / 2 := by linarith
    have h₁ := ih hd₁
    have h₀ := ih hd₀
    have hi₁ : Integrable (monomial (2 * j) (d + 1)) := by
      apply integrable_monomial
      push_cast
      linarith
    have hi₀ : Integrable (monomial (2 * j) d) := by
      apply integrable_monomial
      push_cast
      linarith
    have hrec : moment (2 * (j + 1)) d = moment (2 * j) (d + 1) - moment (2 * j) d := by
      rw [Nat.mul_add, mul_one, moment]
      simp_rw [monomial_add_two]
      exact integral_sub hi₁ hi₀
    let a : ℂ := -d - (j : ℂ) - 1 - 1 / 2
    have ha : 0 < a.re := by simp [a]; linarith
    have hb : 0 < (-(d + 1)).re := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hc : ((j : ℂ) + 1 / 2) ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hΓ := Complex.Gamma_add_one (-(d + 1)) (ne_of_apply_ne Complex.re hb.ne')
    rw [show -(d + 1) + 1 = -d by ring] at hΓ
    have inFirst : -(d + 1) - (j : ℂ) - 1 / 2 = a := by dsimp [a]; ring
    have inSecond : -d - (j : ℂ) - 1 / 2 = a + 1 := by dsimp [a]; ring
    rw [inFirst] at h₁
    rw [inSecond, Complex.Gamma_add_one a (ne_of_apply_ne Complex.re ha.ne')] at h₀
    rw [hrec, sub_mul, h₀, mul_comm (moment (2 * j) (d + 1)), hΓ, mul_assoc,
      mul_comm (Complex.Gamma (-(d + 1))), h₁, Nat.cast_succ,
      show (j : ℂ) + 1 + 1 / 2 = ((j : ℂ) + 1 / 2) + 1 by ring,
      Complex.Gamma_add_one _ hc,
      show -d - ((j : ℂ) + 1) - 1 / 2 = a by dsimp [a]; ring]
    dsimp [a]
    ring

/-- The reciprocal Gamma factor at the shifted exponent removes the real even moment's
poles. -/
theorem moment_even_regularized_eq (j : ℕ) {d : ℂ} (hd : d.re + (j : ℝ) < -1 / 2) :
    (Complex.Gamma (-d - j - 1 / 2))⁻¹ * moment (2 * j) d =
      Complex.Gamma ((j : ℂ) + 1 / 2) * (Complex.Gamma (-d))⁻¹ := by
  have h₁ : Complex.Gamma (-d - (j : ℂ) - 1 / 2) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith)
  have h₀ : Complex.Gamma (-d) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) j])
  let a := Complex.Gamma (-d - (j : ℂ) - 1 / 2)
  let b := Complex.Gamma (-d)
  change a⁻¹ * moment (2 * j) d = _ * b⁻¹
  calc
    _ = a⁻¹ * ((moment (2 * j) d * b) * b⁻¹) := by
      rw [mul_assoc, mul_inv_cancel₀ h₀, mul_one]
    _ = _ := by
      rw [show moment (2 * j) d * b = Complex.Gamma ((j : ℂ) + 1 / 2) * a from
        moment_even_mul_Gamma j hd, ← mul_assoc, mul_left_comm a⁻¹, inv_mul_cancel₀ h₁, mul_one]

theorem differentiable_regularized_evenMoment (j : ℕ) :
    Differentiable ℂ (fun d : ℂ =>
      Complex.Gamma ((j : ℂ) + 1 / 2) * (Complex.Gamma (-d))⁻¹) :=
  (Complex.differentiable_one_div_Gamma.comp differentiable_neg).const_mul _

/-- Odd moments vanish by invariance of Lebesgue measure under reflection. -/
theorem moment_odd_eq_zero {p : ℕ} (hp : Odd p) (d : ℂ) : moment p d = 0 := by
  have h := (Measure.measurePreserving_neg (volume : Measure ℝ)).integral_comp
    measurableEmbedding_neg (monomial p d)
  have hv (y : ℝ) : monomial p d (-y) = -monomial p d y := by
    simp [monomial, hp.neg_pow]
  simp_rw [hv, integral_neg] at h
  change -moment p d = moment p d at h
  linear_combination -h / 2

/-- The power of `1 + y²` for a polynomial of degree at most `m` in the compact
rotation entries, with parameter difference `u`. -/
def chartExponent (m : ℕ) (u : ℂ) : ℂ := -(u + m + 1) / 2

theorem integrable_chartMonomial {m p : ℕ} (hp : p ≤ m) {u : ℂ} (hu : 0 < u.re) :
    Integrable (monomial p (chartExponent m u)) := by
  apply integrable_monomial
  simp [chartExponent]
  linarith [show (p : ℝ) ≤ m by exact_mod_cast hp]

/-- A degree-independent regularizer for the real rank-one chart. -/
def chartRegularizer (u : ℂ) : ℂ :=
  (Complex.Gamma (u / 2))⁻¹ * (Complex.Gamma ((u + 1) / 2))⁻¹

theorem differentiable_chartRegularizer : Differentiable ℂ chartRegularizer :=
  (Complex.differentiable_one_div_Gamma.comp (differentiable_id.div_const _)).mul
    (Complex.differentiable_one_div_Gamma.comp ((differentiable_id.add_const _).div_const _))

theorem chartRegularizer_ne_zero {u : ℂ} (hu : ∀ k : ℤ, u.re ≠ (k : ℝ)) :
    chartRegularizer u ≠ 0 := by
  apply mul_ne_zero <;> apply inv_ne_zero <;> apply Complex.Gamma_ne_zero
  · intro j h
    have hre := congrArg Complex.re h
    simp at hre
    apply hu (-2 * (j : ℤ))
    push_cast
    linarith
  · intro j h
    have hre := congrArg Complex.re h
    simp at hre
    apply hu (-2 * (j : ℤ) - 1)
    push_cast
    linarith

private theorem exists_differentiable_evenChartMoment (m j : ℕ) (hj : 2 * j ≤ m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ u : ℂ, 0 < u.re → f u = chartRegularizer u * moment (2 * j) (chartExponent m u) := by
  let b (u : ℂ) := (u + ((m % 2 : ℕ) : ℂ)) / 2
  let c (u : ℂ) := (u + ((1 - m % 2 : ℕ) : ℂ)) / 2
  let n := m / 2 - j
  have hm : (m : ℂ) = 2 * ((j : ℂ) + n) + ((m % 2 : ℕ) : ℂ) := by
    exact_mod_cast (show m = 2 * (j + n) + m % 2 by dsimp [n]; omega)
  have hr (u : ℂ) :
      chartRegularizer u = (Complex.Gamma (b u))⁻¹ * (Complex.Gamma (c u))⁻¹ := by
    rcases Nat.mod_two_eq_zero_or_one m with hm | hm
    · simp [chartRegularizer, b, c, hm]
    · simp [chartRegularizer, b, c, hm, mul_comm]
  have hb : Differentiable ℂ b := (differentiable_id.add_const _).div_const _
  have hc : Differentiable ℂ c := (differentiable_id.add_const _).div_const _
  have hd : Differentiable ℂ (fun u => chartExponent m u) :=
    ((differentiable_id.add_const _).add_const _).neg.div_const _
  refine ⟨fun u => (ascPochhammer ℂ n).eval (b u) * (Complex.Gamma (c u))⁻¹ *
      (Complex.Gamma ((j : ℂ) + 1 / 2) * (Complex.Gamma (-chartExponent m u))⁻¹),
    (((Polynomial.differentiable _).comp hb).mul
      (Complex.differentiable_one_div_Gamma.comp hc)).mul
      ((Complex.differentiable_one_div_Gamma.comp hd.neg).const_mul _), ?_⟩
  intro u hu
  have hbpos : 0 < (b u).re := by
    simp [b]
    linarith [Nat.cast_nonneg (α := ℝ) (m % 2)]
  have hshift : -chartExponent m u - (j : ℂ) - 1 / 2 = b u + n := by
    dsimp [chartExponent, b]
    rw [hm]
    ring
  have hdpos : (chartExponent m u).re + (j : ℝ) < -1 / 2 := by
    simp [chartExponent]
    linarith [show (2 : ℝ) * (j : ℝ) ≤ m by exact_mod_cast hj]
  have hrec := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (b u) fun k he => by
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ := moment_even_regularized_eq j hdpos
  rw [hshift] at hΓ
  have hn : Complex.Gamma (b u + (n : ℂ)) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) n])
  dsimp only
  rw [← hrec, hr, ← hΓ, div_eq_mul_inv]
  calc
    _ = (Complex.Gamma (b u + (n : ℂ)) * (Complex.Gamma (b u + (n : ℂ)))⁻¹) *
        ((Complex.Gamma (b u))⁻¹ * (Complex.Gamma (c u))⁻¹ *
          moment (2 * j) (chartExponent m u)) := by ring
    _ = _ := by rw [mul_inv_cancel₀ hn, one_mul]

/-- All monomial moments in the chart continue after multiplication by the same regularizer,
independently of the degree bound. -/
theorem exists_differentiable_chartMoment {m p : ℕ} (hp : p ≤ m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ u : ℂ, 0 < u.re → f u = chartRegularizer u * moment p (chartExponent m u) := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.mp he
    exact exists_differentiable_evenChartMoment m j hp
  · refine ⟨fun _ => 0, differentiable_const _, fun u _ => ?_⟩
    rw [moment_odd_eq_zero ho, mul_zero]

/-- Integrals of polynomials in the real chart, with a degree bound `m`, have the same
degree-independent regularizer as their monomial terms. -/
theorem exists_differentiable_polynomialChartIntegral (m : ℕ) (c : Fin (m + 1) → ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun y : ℝ =>
        (∑ p : Fin (m + 1), c p * (y : ℂ) ^ (p : ℕ)) *
          ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u
      Integrable integrand ∧ f u = chartRegularizer u * ∫ y, integrand y := by
  have hm (p : Fin (m + 1)) := exists_differentiable_chartMoment (Nat.le_of_lt_succ p.isLt)
  choose f hf he using hm
  refine ⟨fun u => ∑ p, c p * f p u,
    Differentiable.fun_sum (fun p _ => (hf p).const_mul (c p)), fun u hu => ?_⟩
  have hi (p : Fin (m + 1)) : Integrable (fun y => c p * monomial p (chartExponent m u) y) :=
    (integrable_chartMonomial (Nat.le_of_lt_succ p.isLt) hu).const_mul _
  dsimp only
  simp_rw [Finset.sum_mul, mul_assoc]
  change Integrable (fun y => ∑ p, c p * monomial p (chartExponent m u) y) ∧
    _ = chartRegularizer u * ∫ y, ∑ p, c p * monomial p (chartExponent m u) y
  refine ⟨integrable_finsetSum _ (fun p _ => hi p), ?_⟩
  rw [integral_finsetSum _ (fun p _ => hi p), Finset.mul_sum]
  simp_rw [integral_const_mul, he _ u hu, moment, mul_left_comm (c _) (chartRegularizer u)]

/-- In the cotangent coordinate, the two real Fourier modes of degree `m` use
this chart integral at `a = I` and `a = -I`. -/
theorem exists_differentiable_binomialChartIntegral (m : ℕ) (a : ℂ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun y : ℝ =>
        ((y : ℂ) + a) ^ m * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u
      Integrable integrand ∧ f u = chartRegularizer u * ∫ y, integrand y := by
  have he (y : ℝ) : ((y : ℂ) + a) ^ m =
      ∑ p : Fin (m + 1), (a ^ (m - (p : ℕ)) * (m.choose p : ℂ)) * (y : ℂ) ^ (p : ℕ) := by
    rw [add_pow,
      Fin.sum_univ_eq_sum_range (fun p : ℕ => a ^ (m - p) * (m.choose p : ℂ) * (y : ℂ) ^ p)]
    exact Finset.sum_congr rfl fun p _ => by ring
  simpa only [he] using
    exists_differentiable_polynomialChartIntegral m fun p => a ^ (m - (p : ℕ)) * (m.choose p : ℂ)

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneMoments
