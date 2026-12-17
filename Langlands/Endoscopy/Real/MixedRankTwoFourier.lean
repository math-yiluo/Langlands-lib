import Langlands.LocalFactor.ArchimedeanScaling
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Group.Integral

/-! # Rank-one Fourier calculation for the complex angular principal series

The analytic transform is stated explicitly. The reflection of the Laplace integral,
nonvanishing and sign of the regularized quotient are checked consequences.
-/

noncomputable section
namespace Langlands.Endoscopy.Real.MixedRankTwo
open MeasureTheory Filter Topology Langlands.LocalFactor.Archimedean
open scoped ComplexConjugate _root_.Real

/-- Negative-frequency Fourier integrand with the angular monomial of degree `j`. -/
def moment (d j : ℕ) (s z : ℂ) : ℂ :=
  (conj z) ^ j * ((1 + ‖z‖ ^ 2 : ℝ) : ℂ) ^ (-1 - (d / 2 + s)) *
    complexStandardCharacter (-z)

/-- The complex Haar measure here is twice Euclidean area. Use only in the convergence
half-plane. -/
def fourier (d j : ℕ) (s : ℂ) : ℂ :=
  ∫ z : ℂ, moment d j s z ∂complexStandardMeasure.measure

/-- Logarithmic Laplace integrand, after setting `t = 2π exp x`. -/
def kernel (v : ℂ) (x : ℝ) : ℂ :=
  Complex.exp (v * x - 2 * π * (Real.exp x + Real.exp (-x) : ℝ))

def laplace (v : ℂ) : ℂ := ∫ x : ℝ, kernel v x

/-- The constant independent of the monomial degree. -/
def prefactor (d : ℕ) (s : ℂ) : ℂ :=
  (2 * π : ℂ) * (2 * π : ℂ) ^ (d / 2 + s) / Complex.Gamma (1 + (d / 2 + s))

/-- Proposed entire continuation of the Fourier integral. -/
def transformed (d j : ℕ) (s : ℂ) : ℂ :=
  (-Complex.I) ^ j * prefactor d s * laplace (d / 2 + s - j)

/-- Gaussian moment and Laplace transform evaluation. The integral over `ℂ` is
required only for `0 < s.re`, while the Laplace formula is entire in `s`. -/
def FourierEvaluationStatement : Prop :=
  (∀ v : ℂ, Integrable (kernel v)) ∧
  ∀ d j : ℕ, 0 < d → j ≤ d →
    AnalyticOnNhd ℂ (transformed d j) Set.univ ∧
    ∀ s : ℂ, 0 < s.re → Integrable (moment d j s) complexStandardMeasure.measure ∧
      fourier d j s = transformed d j s

theorem laplace_neg (v : ℂ) : laplace (-v) = laplace v := by
  unfold laplace
  rw [← integral_neg_eq_self (kernel v) volume]
  apply integral_congr_ae
  filter_upwards with x
  simp [kernel, add_comm]

theorem laplace_pos (v : ℝ) (h : Integrable (kernel v)) :
    0 < (laplace v).re := by
  let f : ℝ → ℝ := fun x => Real.exp (v * x - 2 * π * (Real.exp x + Real.exp (-x)))
  have he : kernel v = fun x => (f x : ℂ) := by
    ext x : 1
    simp [kernel, f]
  rw [he] at h
  have hi : Integrable f := by simpa using h.re
  have hp : 0 < ∫ x : ℝ, f x :=
    integral_pos_of_integrable_nonneg_nonzero (by unfold f; fun_prop) hi
      (fun x => (Real.exp_pos _).le) (x := 0) (Real.exp_pos _).ne'
  rwa [laplace, he, integral_complex_ofReal, Complex.ofReal_re]

theorem prefactor_ne_zero (d : ℕ) : prefactor d 0 ≠ 0 := by
  have h : (2 * π : ℂ) ≠ 0 := mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
  exact div_ne_zero (mul_ne_zero h (Complex.cpow_ne_zero_iff.mpr (Or.inl h)))
    (Complex.Gamma_ne_zero_of_re_pos (by simp; positivity))

theorem transformed_zero_ne_zero (h : FourierEvaluationStatement) (d : ℕ) :
    transformed d 0 0 ≠ 0 := by
  have hp := laplace_pos (d / 2) (h.1 _)
  simp only [Complex.ofReal_div, Complex.ofReal_natCast, Complex.ofReal_ofNat] at hp
  simp only [transformed, pow_zero, one_mul, add_zero, Nat.cast_zero, sub_zero]
  exact mul_ne_zero (prefactor_ne_zero d) (fun he => by rw [he] at hp; exact lt_irrefl _ hp)

/-- Before inserting the two numerator signs, the `d`th moment is `(-i)^d`
times the constant moment at the unitary point. -/
theorem transformed_reflection (d : ℕ) :
    transformed d d 0 = (-Complex.I) ^ d * transformed d 0 0 := by
  simp only [transformed, pow_zero, one_mul, Nat.cast_zero, add_zero, sub_zero]
  rw [show (d : ℂ) / 2 - d = -(d / 2 : ℂ) by ring, laplace_neg, mul_assoc]

/-- The one-sided limit of the ordinary convergent integrals gives the regularized value. -/
theorem fourier_limit (h : FourierEvaluationStatement) {d j : ℕ} (hd : 0 < d) (hj : j ≤ d) :
    Tendsto (fun s : ℝ => fourier d j s) (𝓝[>] 0) (𝓝 (transformed d j 0)) := by
  obtain ⟨ha, he⟩ := h.2 d j hd hj
  have hc := (ha 0 (Set.mem_univ _)).continuousAt
  have hi : Tendsto (fun s : ℝ => (s : ℂ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (Complex.continuous_ofReal.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
  apply (hc.tendsto.comp hi).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (he s (by simpa using hs)).2.symm

/-- Comparison using only the two restrictions to the open cell. `A` is the value on
`f`, `B` that on `R(J) f`. Both integrals have an exterior sign `(-1)^d`. -/
theorem phase_of_limits (h : FourierEvaluationStatement) {d : ℕ} (hd : 0 < d)
    {a A B : ℂ} (ha : a ≠ 0)
    (hf : Tendsto (fun s : ℝ => a * ((-1) ^ d * fourier d d s)) (𝓝[>] 0) (𝓝 A))
    (hJ : Tendsto (fun s : ℝ => a * ((-1) ^ d * fourier d 0 s)) (𝓝[>] 0) (𝓝 B)) :
    B ≠ 0 ∧ A = (-Complex.I) ^ d * B := by
  rw [tendsto_nhds_unique hf (((fourier_limit h hd le_rfl).const_mul ((-1 : ℂ) ^ d)).const_mul a),
    tendsto_nhds_unique hJ (((fourier_limit h hd (Nat.zero_le d)).const_mul ((-1 : ℂ) ^ d)).const_mul a)]
  refine ⟨mul_ne_zero ha (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
    (transformed_zero_ne_zero h d)), ?_⟩
  rw [transformed_reflection]
  ring

end Langlands.Endoscopy.Real.MixedRankTwo
