import Langlands.Representation.Archimedean.RealSwapLandingRankOne
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneMoments

/-!
# Continuation of real rank-one Fourier integrals

See the companion Markdown file.
-/

noncomputable section

open MeasureTheory Set
open Langlands.Archimedean.RealBlockFourierFinite
open Langlands.Archimedean.RealSwapLandingRankOne

namespace Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier

set_option autoImplicit false

open RealRankOneMoments

/-- The kernel for the real rank-one operator in the angle coordinate. -/
def modeIntegrand (k : ℤ) (u : ℂ) (θ : ℝ) : ℂ :=
  (Real.sin θ : ℂ) ^ (u - 1) * expMode k θ

private theorem cotan_base_eq (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    1 + cotan θ ^ 2 = (Real.sin θ ^ 2)⁻¹ := by
  have hs := (sin_pos_of_mem_Ioo hθ).ne'
  rw [cotan, ← one_div, div_pow]
  apply (eq_div_iff (pow_ne_zero _ hs)).2
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq θ]

private theorem cotan_jacobian_mul_mode {k : ℤ} {m : ℕ} {a : ℂ}
    (ha : ∀ θ ∈ Ioo 0 Real.pi, ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + a)) ^ m = expMode k θ)
    (u : ℂ) (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    ((Real.sin θ ^ 2)⁻¹ : ℝ) •
        (((cotan θ : ℂ) + a) ^ m * ((1 + cotan θ ^ 2 : ℝ) : ℂ) ^ chartExponent m u) =
      modeIntegrand k u θ := by
  let S : ℂ := (Real.sin θ : ℂ)
  have hs := sin_pos_of_mem_Ioo hθ
  have hS : S ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  have hbase : (((Real.sin θ ^ 2)⁻¹ : ℝ) : ℂ) = S ^ (-(2 : ℂ)) := by
    rw [Complex.cpow_neg, show S ^ (2 : ℂ) = S ^ (2 : ℕ) from Complex.cpow_natCast S 2]
    simp [S]
  have harg : (Complex.log S * (-(2 : ℂ))).im = 0 := by
    dsimp [S]
    rw [← Complex.ofReal_log hs.le]
    simp [Complex.mul_im]
  have hpow : (S ^ (-(2 : ℂ))) ^ chartExponent m u = S ^ (u + m + 1) := by
    rw [← Complex.cpow_mul _ (by rw [harg]; linarith [Real.pi_pos])
      (by rw [harg]; exact Real.pi_pos.le)]
    congr 1
    unfold chartExponent
    ring
  rw [Complex.real_smul, cotan_base_eq θ hθ, hbase, hpow]
  change S ^ (-(2 : ℂ)) * (((cotan θ : ℂ) + a) ^ m * S ^ (u + m + 1)) =
    S ^ (u - 1) * expMode k θ
  rw [← ha θ hθ, mul_pow, ← Complex.cpow_natCast S m]
  calc
    _ = S ^ (-(2 : ℂ) + (u + m + 1)) * ((cotan θ : ℂ) + a) ^ m := by
      rw [Complex.cpow_add (-(2 : ℂ)) (u + m + 1) hS]
      ring
    _ = _ := by
      rw [← mul_assoc, ← Complex.cpow_add (u - 1) (m : ℂ) hS]
      congr 2
      ring

private theorem exists_differentiable_mode_of_cotan {k : ℤ} (m : ℕ) (a : ℂ)
    (ha : ∀ θ ∈ Ioo 0 Real.pi, ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + a)) ^ m = expMode k θ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      IntegrableOn (modeIntegrand k u) (Ioo 0 Real.pi) ∧
      f u = chartRegularizer u * ∫ θ in Ioo 0 Real.pi, modeIntegrand k u θ := by
  obtain ⟨f, hf, he⟩ := exists_differentiable_binomialChartIntegral m a
  refine ⟨f, hf, fun u hu => ?_⟩
  let G := fun y : ℝ => ((y : ℂ) + a) ^ m * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u
  obtain ⟨hi, heq⟩ := he u hu
  have hj := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo
    (fun θ hθ => (hasDerivAt_cotan (sin_pos_of_mem_Ioo hθ).ne').hasDerivWithinAt)
    cotan_injOn G
  rw [cotan_image, integrableOn_univ] at hj
  refine ⟨(hj.mp hi).congr_fun (fun θ hθ => ?_) measurableSet_Ioo, ?_⟩
  · dsimp only
    rw [abs_neg, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    exact cotan_jacobian_mul_mode ha u θ hθ
  · rw [show f u = chartRegularizer u * ∫ y, G y from heq, integral_eq_integral_cotan]
    exact congrArg (chartRegularizer u * ·) <|
      setIntegral_congr_fun measurableSet_Ioo (cotan_jacobian_mul_mode ha u)

private theorem sin_mul_cotan_add_I (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    (Real.sin θ : ℂ) * ((cotan θ : ℂ) + Complex.I) = Complex.exp ((θ : ℂ) * Complex.I) := by
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, cotan, Complex.ofReal_div]
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hs]

private theorem sin_mul_cotan_sub_I (θ : ℝ) (hθ : θ ∈ Ioo 0 Real.pi) :
    (Real.sin θ : ℂ) * ((cotan θ : ℂ) + -Complex.I) = Complex.exp (-(θ : ℂ) * Complex.I) := by
  have hs : (Real.sin θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (sin_pos_of_mem_Ioo hθ).ne'
  rw [Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos,
    ← Complex.ofReal_sin, cotan, Complex.ofReal_div]
  rw [mul_add, ← mul_div_assoc, mul_div_cancel_left₀ _ hs, mul_neg, neg_mul]

/-- A single entire factor regularizes the sine-power transform of every Fourier mode. -/
theorem exists_differentiable_modeIntegral (k : ℤ) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      IntegrableOn (modeIntegrand k u) (Ioo 0 Real.pi) ∧
      f u = chartRegularizer u * ∫ θ in Ioo 0 Real.pi, modeIntegrand k u θ := by
  cases k with
  | ofNat m =>
    apply exists_differentiable_mode_of_cotan m Complex.I
    intro θ hθ
    rw [sin_mul_cotan_add_I θ hθ, ← Complex.exp_nat_mul, expMode]
    congr 1
    simp only [Int.ofNat_eq_natCast, Int.cast_natCast]
    ring
  | negSucc m =>
    apply exists_differentiable_mode_of_cotan (m + 1) (-Complex.I)
    intro θ hθ
    rw [sin_mul_cotan_sub_I θ hθ, ← Complex.exp_nat_mul, expMode]
    congr 1
    simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    ring

/-- The real rank-one sine-power transform of a trigonometric polynomial continues
after multiplication by the same factor as a single Fourier mode. -/
theorem exists_differentiable_trigPolyIntegral {D : ℕ} {F : ℝ → ℂ} (hF : F ∈ trigPoly D) :
    ∃ f : ℂ → ℂ, Differentiable ℂ f ∧ ∀ u : ℂ, 0 < u.re →
      let integrand := fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F θ
      IntegrableOn integrand (Ioo 0 Real.pi) ∧
      f u = chartRegularizer u * ∫ θ in Ioo 0 Real.pi, integrand θ := by
  choose f hf he using exists_differentiable_modeIntegral
  let c (j : ℤ) := (2 * (Real.pi : ℂ))⁻¹ * coeff j F
  let J := Finset.Icc (-(D : ℤ)) D
  refine ⟨fun u => ∑ j ∈ J, c j * f j u,
    Differentiable.fun_sum (fun j _ => (hf j).const_mul (c j)), fun u hu => ?_⟩
  have hsum : (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F θ) =
      fun θ => ∑ j ∈ J, c j * modeIntegrand j u θ := by
    funext θ
    rw [eq_sum_coeff_of_mem_trigPoly hF θ, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold c modeIntegrand; ring
  have hi (j : ℤ) : IntegrableOn (fun θ => c j * modeIntegrand j u θ) (Ioo 0 Real.pi) :=
    (he j u hu).1.const_mul _
  dsimp only
  rw [hsum]
  refine ⟨integrable_finsetSum _ (fun j _ => hi j), ?_⟩
  rw [integral_finsetSum _ (fun j _ => hi j), Finset.mul_sum]
  simp_rw [integral_const_mul, (he _ u hu).2, mul_left_comm (c _) (chartRegularizer u)]

end Langlands.NormalizedIntertwining.Archimedean.RealRankOneFourier
