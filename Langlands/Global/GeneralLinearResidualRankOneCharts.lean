import Langlands.Global.GeneralLinearResidualArchimedeanQuotient
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity
import Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneChart

/-! # Exponential strip estimates for rank-one chart integrals -/
noncomputable section
open MeasureTheory Set
open Langlands.ComplexAnalysis
open Langlands.ComplexAnalysis.HasStripQuotientExtension
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Langlands.NormalizedIntertwining.Archimedean

namespace RealRankOneMoments

theorem chartMoment_extension (m p : ℕ) :
    HasStripQuotientExtension (fun u => moment p (chartExponent m u)) := by
  rcases Nat.even_or_odd p with he | ho
  · obtain ⟨j, rfl⟩ := even_iff_exists_two_mul.mp he
    have h₁ := gamma.div_add ((m : ℂ) - 2 * j) (c := 2) (by norm_num)
    have h₂ := inv_gamma.div_add ((m : ℂ) + 1) (c := 2) (by norm_num)
    refine (((const (Complex.Gamma ((j : ℂ) + 1 / 2))).mul h₁).mul h₂).congr
      (2 * (j : ℝ)) (fun u hu => ?_)
    let d := chartExponent m u
    have hd : d.re + (j : ℝ) < -1 / 2 := by
      simp [d, chartExponent]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hn : Complex.Gamma (-d) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) j])
    rw [show (u + ((m : ℂ) - 2 * j)) / ((2 : ℝ) : ℂ) = -d - j - 1 / 2 by
          simp only [d, chartExponent, Complex.ofReal_ofNat]; ring,
        show (u + ((m : ℂ) + 1)) / ((2 : ℝ) : ℂ) = -d by
          simp only [d, chartExponent, Complex.ofReal_ofNat]; ring,
        ← moment_even_mul_Gamma j hd, mul_inv_cancel_right₀ hn]
  · simp only [moment_odd_eq_zero ho]
    exact .const 0

theorem binomialIntegral_extension (m : ℕ) (a : ℂ) :
    HasStripQuotientExtension (fun u =>
      ∫ y : ℝ, ((y : ℂ) + a) ^ m * ((1 + y ^ 2 : ℝ) : ℂ) ^ chartExponent m u) := by
  let c (p : Fin (m + 1)) := a ^ (m - (p : ℕ)) * (m.choose p : ℂ)
  have he (y : ℝ) : ((y : ℂ) + a) ^ m = ∑ p, c p * (y : ℂ) ^ (p : ℕ) := by
    dsimp [c]
    rw [add_pow,
      Fin.sum_univ_eq_sum_range (fun p : ℕ => a ^ (m - p) * (m.choose p : ℂ) * (y : ℂ) ^ p)]
    exact Finset.sum_congr rfl fun p _ => by ring
  refine (HasStripQuotientExtension.sum Finset.univ (fun p _ =>
    (const (c p)).mul (chartMoment_extension m p))).congr 0 (fun u hu => ?_)
  have hi (p : Fin (m + 1)) : Integrable (fun y => c p * monomial p (chartExponent m u) y) :=
    (integrable_chartMonomial (Nat.le_of_lt_succ p.isLt) hu).const_mul _
  simp_rw [he, Finset.sum_mul, mul_assoc]
  change _ = ∫ y, ∑ p, c p * monomial p (chartExponent m u) y
  rw [integral_finsetSum _ (fun p _ => hi p)]
  simp only [integral_const_mul, moment]

end RealRankOneMoments

namespace RealRankOneFourier
open Langlands.Archimedean.RealBlockFourierFinite Langlands.Archimedean.RealSwapLandingRankOne
open private cotan_positive_mode cotan_negative_mode cotan_mode_integral_eq from
  Langlands.Representation.NormalizedIntertwining.Archimedean.RealRankOneParity

theorem modeIntegral_extension (k : ℤ) : HasStripQuotientExtension (modeIntegral k) := by
  obtain ⟨a, ha⟩ : ∃ a : ℂ, ∀ θ ∈ Ioo 0 Real.pi,
      ((Real.sin θ : ℂ) * ((cotan θ : ℂ) + a)) ^ k.natAbs = expMode k θ := by
    cases k with
    | ofNat m => exact ⟨Complex.I, cotan_positive_mode m⟩
    | negSucc m =>
      refine ⟨-Complex.I, fun θ hθ => ?_⟩
      have hm : -(↑(m + 1) : ℤ) = Int.negSucc m := by omega
      simpa only [Int.natAbs_negSucc, Nat.succ_eq_add_one, hm] using
        cotan_negative_mode (m + 1) θ hθ
  exact (RealRankOneMoments.binomialIntegral_extension k.natAbs a).congr 0
    fun u _ => cotan_mode_integral_eq ha u

/-- The real sine-power transform in the angle variable. -/
def angleTransformAtZero (F : ℝ → ℂ) (u : ℂ) : ℂ :=
  ∫ θ in Ioo 0 Real.pi, (Real.sin θ : ℂ) ^ (u - 1) * F θ

theorem angleTransformAtZero_extension {D : ℕ} {F : ℝ → ℂ} (hF : F ∈ trigPoly D) :
    HasStripQuotientExtension (angleTransformAtZero F) := by
  let c (j : ℤ) := (2 * (Real.pi : ℂ))⁻¹ * coeff j F
  let J := Finset.Icc (-(D : ℤ)) D
  refine (HasStripQuotientExtension.sum J (fun j _ =>
    (const (c j)).mul (modeIntegral_extension j))).congr 0 (fun u hu => ?_)
  have he : (fun θ : ℝ => (Real.sin θ : ℂ) ^ (u - 1) * F θ) =
      fun θ => ∑ j ∈ J, c j * modeIntegrand j u θ := by
    funext θ
    rw [eq_sum_coeff_of_mem_trigPoly hF θ, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by unfold c modeIntegrand; ring
  have hi (j : ℤ) : IntegrableOn (fun θ => c j * modeIntegrand j u θ) (Ioo 0 Real.pi) := by
    obtain ⟨_, _, h⟩ := exists_differentiable_modeIntegral j
    exact (h u hu).1.const_mul _
  rw [angleTransformAtZero, he, integral_finsetSum _ (fun j _ => hi j)]
  simp only [integral_const_mul, modeIntegral]

end RealRankOneFourier

namespace ComplexRankOneMoments

theorem chartMoment_extension (m p q : ℕ) :
    HasStripQuotientExtension (fun u => moment p q (chartExponent m u)) := by
  by_cases hp : p = q
  · subst q
    have h₁ := gamma.translate ((m : ℂ) / 2 - p)
    have h₂ := inv_gamma.translate (1 + (m : ℂ) / 2)
    refine (((const ((Real.pi : ℂ) * Complex.Gamma ((p : ℂ) + 1))).mul h₁).mul h₂).congr
      p (fun u hu => ?_)
    let d := chartExponent m u
    have hd : d.re + (p : ℝ) < -1 := by
      simp [d, chartExponent]
      linarith [Nat.cast_nonneg (α := ℝ) m]
    have hn : Complex.Gamma (-d) ≠ 0 :=
      Complex.Gamma_ne_zero_of_re_pos (by simp; linarith [Nat.cast_nonneg (α := ℝ) p])
    rw [show u + ((m : ℂ) / 2 - p) = -d - p - 1 by dsimp [d, chartExponent]; ring,
        show u + (1 + (m : ℂ) / 2) = -d by dsimp [d, chartExponent]; ring,
        ← moment_diag_mul_Gamma p hd, mul_inv_cancel_right₀ hn]
  · simp only [moment_eq_zero_of_ne hp]
    exact .const 0

end ComplexRankOneMoments

namespace ComplexRankOneChart
open Langlands.Archimedean.UnitaryFinitePolynomial (coordValue)
open Langlands.Archimedean.ComplexUnitary (chartCompact swapRadial)
open ComplexRankOneMoments
open private exists_chartExpansion from
  Langlands.Representation.NormalizedIntertwining.Archimedean.ComplexRankOneChart

/-- The complex radial integral with polynomial compact factor. -/
def polynomialTransform (P : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℂ) (u : ℂ) : ℂ :=
  ∫ z : ℂ, swapRadial u z * MvPolynomial.eval (coordValue (chartCompact z)) P

theorem polynomialTransform_extension
    (P : MvPolynomial ((Fin 2 × Fin 2) ⊕ (Fin 2 × Fin 2)) ℂ) (parity : ℕ)
    (hparity : parity < 2) (hP : ∀ z : ℂ,
      MvPolynomial.eval (coordValue (negateUnitary (chartCompact z))) P =
        (-1 : ℂ) ^ parity * MvPolynomial.eval (coordValue (chartCompact z)) P) :
    HasStripQuotientExtension (polynomialTransform P) := by
  obtain ⟨terms, c, m, p, q, hdeg, _, hchart⟩ := exists_chartExpansion P parity hparity hP
  refine (HasStripQuotientExtension.sum terms (fun i _ =>
    (const (c i)).mul (chartMoment_extension (m i) (p i) (q i)))).congr 0 (fun u hu => ?_)
  have hi (i) (hi : i ∈ terms) : Integrable (fun z =>
      c i * monomial (p i) (q i) (chartExponent (m i) u) z) :=
    (integrable_chartMonomial (hdeg i hi) hu).const_mul _
  simp_rw [polynomialTransform, hchart]
  rw [integral_finsetSum _ hi]
  simp only [integral_const_mul, moment]

end ComplexRankOneChart
end Langlands.NormalizedIntertwining.Archimedean
