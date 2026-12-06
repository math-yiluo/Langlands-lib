import Langlands.Representation.Archimedean.ComplexPartialSqCpowIntegral
import Langlands.Representation.Archimedean.RealBlockFourierFinite
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-!
# Complex rank-one moments

See the companion Markdown file.
-/

noncomputable section

open MeasureTheory Set
open Langlands.Archimedean.RealBlockFourierFinite (expMode)

namespace Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneMoments

set_option autoImplicit false

/-- A monomial in `z` and its conjugate in the complex rank-one chart. -/
def monomial (p q : ℕ) (d : ℂ) (z : ℂ) : ℂ :=
  z ^ p * (starRingEnd ℂ z) ^ q * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d

/-- The corresponding chart moment. -/
def moment (p q : ℕ) (d : ℂ) : ℂ := ∫ z, monomial p q d z

theorem integrable_monomial (p q : ℕ) {d : ℂ}
    (hd : d.re + ((p : ℝ) + q) / 2 < -1) : Integrable (monomial p q d) := by
  have hpos (z : ℂ) : 0 < 1 + ‖z‖ ^ 2 := by positivity
  have hc : Continuous (monomial p q d) := by
    unfold monomial
    refine ((continuous_id.pow p).mul (Complex.continuous_conj.pow q)).mul ?_
    exact (Complex.continuous_ofReal.comp (continuous_const.add (continuous_norm.pow 2))).cpow
      continuous_const (fun z => Complex.ofReal_mem_slitPlane.mpr (hpos z))
  refine (Langlands.Archimedean.ComplexPartialSqIntegral.integrable_add_sq_rpow one_pos hd).mono'
    hc.aestronglyMeasurable (ae_of_all _ fun z => ?_)
  rw [monomial, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_conj, ← pow_add,
    Complex.norm_cpow_eq_rpow_re_of_pos (hpos z), add_comm d.re, Real.rpow_add (hpos z)]
  gcongr
  have hs : ‖z‖ ≤ Real.sqrt (1 + ‖z‖ ^ 2) := by
    calc
      ‖z‖ = Real.sqrt (‖z‖ ^ 2) := (Real.sqrt_sq (norm_nonneg z)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by linarith)
  calc
    ‖z‖ ^ (p + q) ≤ Real.sqrt (1 + ‖z‖ ^ 2) ^ (p + q) :=
      pow_le_pow_left₀ (norm_nonneg _) hs _
    _ = (1 + ‖z‖ ^ 2) ^ (((p : ℝ) + q) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (hpos z).le]
      push_cast
      congr 1
      ring

private theorem monomial_diag (j : ℕ) (d : ℂ) (z : ℂ) :
    monomial j j d z = ((‖z‖ ^ 2 : ℝ) : ℂ) ^ j * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d := by
  rw [monomial, ← mul_pow, Complex.mul_conj', Complex.ofReal_pow]

private theorem monomial_diag_succ (j : ℕ) (d : ℂ) (z : ℂ) :
    monomial (j + 1) (j + 1) d z = monomial j j (d + 1) z - monomial j j d z := by
  have h : ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
  simp_rw [monomial_diag]
  rw [pow_succ, Complex.cpow_add d 1 h, Complex.cpow_one]
  push_cast
  ring

/-- The diagonal moments are beta integrals, expressed as a Gamma identity. -/
theorem moment_diag_mul_Gamma (j : ℕ) {d : ℂ} (hd : d.re + (j : ℝ) < -1) :
    moment j j d * Complex.Gamma (-d) =
      (Real.pi : ℂ) * Complex.Gamma ((j : ℂ) + 1) * Complex.Gamma (-d - j - 1) := by
  induction j generalizing d with
  | zero =>
    have hd' : d.re < -1 := by simpa using hd
    have hd₀ : (-d - 1 : ℂ) ≠ 0 :=
      ne_of_apply_ne Complex.re (by simp; linarith)
    rw [show moment 0 0 d = ∫ z : ℂ, ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ d by
      simp [moment, monomial]]
    rw [Langlands.Archimedean.ComplexPartialSqCpow.integral_add_sq_cpow one_pos hd']
    simp only [Complex.ofReal_one, Complex.one_cpow, mul_one, Nat.cast_zero, zero_add,
      Complex.Gamma_one, sub_zero]
    rw [← show -d - 1 + 1 = -d by ring, Complex.Gamma_add_one _ hd₀]
    have h : d + 1 ≠ 0 :=
      Langlands.Archimedean.ComplexPartialSqCpow.add_one_ne_zero_of_re hd'
    rw [show -d - 1 = -(d + 1) by ring, add_sub_cancel_right,
      neg_mul, neg_mul, mul_neg, neg_neg, ← mul_assoc, div_mul_cancel₀ _ h]
  | succ j ih =>
    simp only [Nat.cast_succ] at hd
    have hd₁ : (d + 1).re + (j : ℝ) < -1 := by
      simp only [Complex.add_re, Complex.one_re]
      linarith
    have hd₀ : d.re + (j : ℝ) < -1 := by linarith
    have h₁ := ih hd₁
    have h₀ := ih hd₀
    have hi₁ : Integrable (monomial j j (d + 1)) := by apply integrable_monomial; linarith
    have hi₀ : Integrable (monomial j j d) := by apply integrable_monomial; linarith
    have hrec : moment (j + 1) (j + 1) d = moment j j (d + 1) - moment j j d := by
      unfold moment
      simp_rw [monomial_diag_succ]
      exact integral_sub hi₁ hi₀
    let a : ℂ := -d - (j : ℂ) - 1 - 1
    have ha : 0 < a.re := by simp [a]; linarith
    have hb : 0 < (-(d + 1)).re := by
      simp only [Complex.neg_re, Complex.add_re, Complex.one_re]
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hc : ((j : ℂ) + 1) ≠ 0 := by
      intro he
      have := congrArg Complex.re he
      simp at this
      linarith [Nat.cast_nonneg (α := ℝ) j]
    have hΓ := Complex.Gamma_add_one (-(d + 1)) (ne_of_apply_ne Complex.re hb.ne')
    rw [show -(d + 1) + 1 = -d by ring] at hΓ
    rw [show -(d + 1) - (j : ℂ) - 1 = a by dsimp [a]; ring] at h₁
    rw [show -d - (j : ℂ) - 1 = a + 1 by dsimp [a]; ring,
      Complex.Gamma_add_one a (ne_of_apply_ne Complex.re ha.ne')] at h₀
    rw [hrec, sub_mul, h₀, mul_comm (moment j j (d + 1)), hΓ, mul_assoc,
      mul_comm (Complex.Gamma (-(d + 1))), h₁, Nat.cast_succ, Complex.Gamma_add_one _ hc,
      show -d - ((j : ℂ) + 1) - 1 = a by dsimp [a]; ring]
    dsimp [a]
    ring

private theorem angularIntegral_eq_zero {k : ℤ} (hk : k ≠ 0) :
    ∫ θ in Ioo (-Real.pi) Real.pi, expMode k θ = 0 := by
  have hπ := Real.pi_pos
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith)]
  have hc : (k : ℂ) * Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Complex.I_ne_zero
  have he (θ : ℝ) : expMode k θ = Complex.exp (((k : ℂ) * Complex.I) * (θ : ℂ)) := by
    unfold expMode
    congr 1
    ring
  simp_rw [he]
  rw [integral_exp_mul_complex hc, Complex.ofReal_neg]
  have ha : ((k : ℂ) * Complex.I) * (Real.pi : ℂ) =
      ((k : ℂ) * Complex.I) * (-(Real.pi : ℂ)) +
        (k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [ha, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, sub_self, zero_div]

private theorem monomial_polar (p q : ℕ) (d : ℂ) (x : ℝ × ℝ) (hx : x ∈ polarCoord.target) :
    x.1 • monomial p q d (Complex.polarCoord.symm x) =
      ((x.1 : ℂ) ^ (p + q + 1) * ((1 + x.1 ^ 2 : ℝ) : ℂ) ^ d) *
        expMode ((p : ℤ) - q) x.2 := by
  have hr : 0 < x.1 := hx.1
  have hz : Complex.polarCoord.symm x = (x.1 : ℂ) * Complex.exp ((x.2 : ℂ) * Complex.I) := by
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, ← Complex.ofReal_cos,
      ← Complex.ofReal_sin]
  have hz' : starRingEnd ℂ (Complex.polarCoord.symm x) =
      (x.1 : ℂ) * Complex.exp (-(x.2 : ℂ) * Complex.I) := by
    rw [hz, map_mul, ← Complex.exp_conj, map_mul]
    simp only [Complex.conj_ofReal, Complex.conj_I]
    congr 2
    ring
  have he : expMode ((p : ℤ) - q) x.2 =
      Complex.exp ((x.2 : ℂ) * Complex.I) ^ p * Complex.exp (-(x.2 : ℂ) * Complex.I) ^ q := by
    rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, ← Complex.exp_add, expMode]
    push_cast
    congr 1
    ring
  rw [monomial, Complex.norm_polarCoord_symm, abs_of_pos hr, hz', hz, Complex.real_smul,
    mul_pow, mul_pow, he, pow_add, pow_succ]
  ring

/-- The angular integration annihilates every off-diagonal monomial. -/
theorem moment_eq_zero_of_ne {p q : ℕ} (h : p ≠ q) (d : ℂ) : moment p q d = 0 := by
  have hk : (p : ℤ) - q ≠ 0 := by
    intro he
    exact h (by exact_mod_cast sub_eq_zero.mp he)
  unfold moment
  rw [← Complex.integral_comp_polarCoord_symm,
    setIntegral_congr_fun polarCoord.open_target.measurableSet (monomial_polar p q d),
    polarCoord_target, Measure.volume_eq_prod,
    setIntegral_prod_mul (fun r : ℝ => (r : ℂ) ^ (p + q + 1) * ((1 + r ^ 2 : ℝ) : ℂ) ^ d)
      (expMode ((p : ℤ) - q)), angularIntegral_eq_zero hk, mul_zero]

/-- The chart exponent for a term with total compact denominator degree `m`. -/
def chartExponent (m : ℕ) (u : ℂ) : ℂ := -u - 1 - (m : ℂ) / 2

/-- The reciprocal Gamma factor for compact degree of the given parity. -/
def chartRegularizer (parity : ℕ) (u : ℂ) : ℂ :=
  (Complex.Gamma (u + (parity : ℂ) / 2))⁻¹

theorem integrable_chartMonomial {m p q : ℕ} (hpq : p + q ≤ m) {u : ℂ}
    (hu : 0 < u.re) : Integrable (monomial p q (chartExponent m u)) := by
  apply integrable_monomial
  simp [chartExponent]
  linarith [show (p : ℝ) + q ≤ m by exact_mod_cast hpq]

private theorem exists_differentiable_diagonalChartMoment (m j : ℕ) (hj : 2 * j ≤ m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ u : ℂ, 0 < u.re →
        f u = chartRegularizer (m % 2) u * moment j j (chartExponent m u) := by
  let b (u : ℂ) := u + ((m % 2 : ℕ) : ℂ) / 2
  let n := m / 2 - j
  have hm : (m : ℂ) = 2 * ((j : ℂ) + n) + ((m % 2 : ℕ) : ℂ) := by
    exact_mod_cast (show m = 2 * (j + n) + m % 2 by dsimp [n]; omega)
  have hb : Differentiable ℂ b := differentiable_id.add_const _
  have hd : Differentiable ℂ (chartExponent m) :=
    (differentiable_id.neg.sub_const _).sub_const _
  refine ⟨fun u => (Real.pi : ℂ) * Complex.Gamma ((j : ℂ) + 1) *
      ((ascPochhammer ℂ n).eval (b u) * (Complex.Gamma (-chartExponent m u))⁻¹),
    (((Polynomial.differentiable _).comp hb).mul
      (Complex.differentiable_one_div_Gamma.comp hd.neg)).const_mul _, ?_⟩
  intro u hu
  have hbpos : 0 < (b u).re := by
    simp [b]
    linarith [Nat.cast_nonneg (α := ℝ) (m % 2)]
  have hshift : -chartExponent m u - (j : ℂ) - 1 = b u + n := by
    dsimp [chartExponent, b]
    rw [hm]
    ring
  have hdpos : (chartExponent m u).re + (j : ℝ) < -1 := by
    simp [chartExponent]
    linarith [show (2 : ℝ) * (j : ℝ) ≤ m by exact_mod_cast hj]
  have hrec := Complex.Gamma_add_nat_div_Gamma_eq (n := n) (b u) fun k he => by
    have hh := congrArg Complex.re he
    simp at hh
    linarith [Nat.cast_nonneg (α := ℝ) k]
  have hΓ := moment_diag_mul_Gamma j hdpos
  rw [hshift] at hΓ
  have hden : Complex.Gamma (-chartExponent m u) ≠ 0 :=
    Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) j])
  change _ = (Complex.Gamma (b u))⁻¹ * _
  dsimp only
  rw [← hrec, div_eq_mul_inv]
  calc
    _ = ((Real.pi : ℂ) * Complex.Gamma ((j : ℂ) + 1) *
        Complex.Gamma (b u + (n : ℂ))) *
        ((Complex.Gamma (b u))⁻¹ * (Complex.Gamma (-chartExponent m u))⁻¹) := by ring
    _ = _ := by
      rw [← hΓ]
      calc
        _ = (Complex.Gamma (-chartExponent m u) * (Complex.Gamma (-chartExponent m u))⁻¹) *
            ((Complex.Gamma (b u))⁻¹ * moment j j (chartExponent m u)) := by ring
        _ = _ := by rw [mul_inv_cancel₀ hden, one_mul]

/-- Each monomial chart integral continues after multiplication by a factor
that depends only on the parity of its compact denominator degree. -/
theorem exists_differentiable_chartMoment {m p q : ℕ} (hpq : p + q ≤ m) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧
      ∀ u : ℂ, 0 < u.re →
        f u = chartRegularizer (m % 2) u * moment p q (chartExponent m u) := by
  by_cases h : p = q
  · subst q
    exact exists_differentiable_diagonalChartMoment m p (by omega)
  · refine ⟨fun _ => 0, differentiable_const _, fun u _ => ?_⟩
    rw [moment_eq_zero_of_ne h, mul_zero]

/-- A finite sum of chart monomials with the same compact degree parity admits
the same entire continuation after regularization. -/
theorem exists_differentiable_chartIntegral {ι : Type*} (terms : Finset ι)
    (c : ι → ℂ) (m p q : ι → ℕ) (parity : ℕ)
    (hdeg : ∀ i ∈ terms, p i + q i ≤ m i) (hpar : ∀ i ∈ terms, m i % 2 = parity) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun z : ℂ =>
        ∑ i ∈ terms, c i * monomial (p i) (q i) (chartExponent (m i) u) z
      Integrable integrand ∧ f u = chartRegularizer parity u * ∫ z, integrand z := by
  classical
  have hm (i : terms) := exists_differentiable_chartMoment (hdeg i i.property)
  choose f hf he using hm
  refine ⟨fun u => ∑ i : terms, c i * f i u,
    Differentiable.fun_sum (fun i _ => (hf i).const_mul (c i)), fun u hu => ?_⟩
  have hi (i : terms) : Integrable (fun z =>
      c i * monomial (p i) (q i) (chartExponent (m i) u) z) :=
    (integrable_chartMonomial (hdeg i i.property) hu).const_mul _
  dsimp only
  simp_rw [← Finset.sum_coe_sort terms]
  refine ⟨integrable_finsetSum _ (fun i _ => hi i), ?_⟩
  rw [integral_finsetSum _ (fun i _ => hi i), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [he i u hu, hpar i i.property, moment, integral_const_mul]
  ring

end Langlands.NormalizedIntertwining.Archimedean.ComplexRankOneMoments
