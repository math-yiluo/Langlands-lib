import Langlands.Shimura.Unitary.HarrisBallInduced
import Langlands.Shimura.Unitary.HarrisBallOrbitIntegral
import Langlands.Shimura.Unitary.HarrisBallRadialOrthant
import Langlands.Shimura.Unitary.HarrisEllipticWeightedOrbitalKernel

/-! # The elliptic orbital integral in ball coordinates -/

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

set_option autoImplicit false

namespace Langlands.Shimura

open Langlands.Analysis

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "lastIndex" => Fin.last r

/-- The squared Hilbert–Schmidt norm of a matrix in the signature model. -/
def harrisRankOneSquaredHeight (a : A) : ℝ :=
  ∑ i, ∑ j, Complex.normSq (a i j)

theorem harrisRankOneSquaredHeight_eq {a : A} (ha : star a * J * a = J) :
    harrisRankOneSquaredHeight a = 4 * Complex.normSq (a lastIndex lastIndex) + r - 3 := by
  have hrows (i : Fin r) :
      ∑ j : Fin (r + 1), Complex.normSq (a i.castSucc j) =
        1 + 2 * Complex.normSq (a i.castSucc lastIndex) := by
    rw [Fin.sum_univ_castSucc]
    linarith [sum_normSq_row_castSucc ha i]
  have hlast : ∑ j : Fin (r + 1), Complex.normSq (a lastIndex j) =
      2 * Complex.normSq (a lastIndex lastIndex) - 1 := by
    rw [Fin.sum_univ_castSucc]
    linarith [sum_normSq_row_last ha]
  rw [harrisRankOneSquaredHeight, Fin.sum_univ_castSucc, hlast]
  simp_rw [hrows, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  linarith [sum_normSq_col_last ha]

/-- Conjugate the diagonal with negative-line eigenvalue `1` by the reflection
carrying the origin of the ball to `b`. -/
def harrisEllipticBallConjugate (u b : V) : A :=
  ballReflection b * Matrix.diagonal (Fin.snoc u 1) * ballReflection b

private theorem preserves_mul {x y : A} (hx : star x * J * x = J)
    (hy : star y * J * y = J) : star (x * y) * J * (x * y) = J := by
  rw [star_mul]
  calc
    star y * star x * J * (x * y) = star y * (star x * J * x) * y := by
      simp only [mul_assoc]
    _ = J := by rw [hx, hy]

private theorem harrisEllipticBallConjugate_preserves {u b : V} (hu : ∀ i, ‖u i‖ = 1)
    (hb : b ∈ harrisNegativeBallSet r) :
    star (harrisEllipticBallConjugate u b) * J * harrisEllipticBallConjugate u b = J := by
  have hd : star (Matrix.diagonal (Fin.snoc u 1)) * J * Matrix.diagonal (Fin.snoc u 1) = J := by
    let d : Fin (r + 1) → ℂ := Fin.snoc u 1
    have hunit (i : Fin (r + 1)) : star (d i) * d i = 1 := by
      induction i using Fin.lastCases with
      | last => simp [d]
      | cast i =>
        dsimp only [d]
        rw [Fin.snoc_castSucc]
        change (starRingEnd ℂ) (u i) * u i = 1
        rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
          hu i, one_pow, Complex.ofReal_one]
    rw [signatureMatrix, Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
      Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    ext i
    change (star (d i) * _) * d i = _
    rw [mul_right_comm, hunit, one_mul]
  have hr := ballReflection_preserves hb
  exact preserves_mul (preserves_mul hr hd) hr

theorem harrisEllipticBallConjugate_last_last (u : V) {b : V}
    (hb : b ∈ harrisNegativeBallSet r) :
    harrisEllipticBallConjugate u b lastIndex lastIndex =
      1 + ∑ i, (1 - u i) * (affineSimplexToOrthant (fun j => Complex.normSq (b j)) i : ℂ) := by
  have hb' : harrisBallNormSq b < 1 := hb
  let q := 1 - harrisBallNormSq b
  have hq : 0 < q := sub_pos.mpr hb'
  have hs : (ballHeight b : ℂ) ^ 2 = (q : ℂ) := by
    rw [← Complex.ofReal_pow, ballHeight_sq hb']
  have hsum : (q : ℂ) = 1 - ∑ i, (Complex.normSq (b i) : ℂ) := by
    simp [q, harrisBallNormSq]
  have hn : (q : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  unfold harrisEllipticBallConjugate
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_diagonal, Fin.snoc_castSucc, Fin.snoc_last, mul_one,
    ballReflection_last_last hb', ballReflection_last_castSucc hb', ballReflection_castSucc_last hb']
  have hterm (i : Fin r) :
      star (b i) / (ballHeight b : ℂ) * u i * (-b i / (ballHeight b : ℂ)) =
        -(u i * (Complex.normSq (b i) : ℂ)) / (q : ℂ) := by
    rw [← hs, Complex.normSq_eq_conj_mul_self]
    change (star (b i) / (ballHeight b : ℂ)) * u i * (-b i / (ballHeight b : ℂ)) =
      -(u i * (star (b i) * b i)) / (ballHeight b : ℂ) ^ 2
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hterm]
  rw [show (-1 / (ballHeight b : ℂ)) * (-1 / (ballHeight b : ℂ)) = 1 / (q : ℂ) by
    rw [← hs]
    simp only [div_eq_mul_inv]
    ring]
  simp only [affineSimplexToOrthant, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul,
    Complex.ofReal_inv]
  change (∑ i, -(u i * (Complex.normSq (b i) : ℂ)) / (q : ℂ)) + 1 / (q : ℂ) =
    1 + ∑ i, (1 - u i) * ((q : ℂ)⁻¹ * (Complex.normSq (b i) : ℂ))
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sub_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_neg_distrib]
  rw [show (∑ i, (q : ℂ)⁻¹ * (Complex.normSq (b i) : ℂ)) =
      (q : ℂ)⁻¹ * ∑ i, (Complex.normSq (b i) : ℂ) from (Finset.mul_sum ..).symm]
  rw [show (∑ i, u i * ((q : ℂ)⁻¹ * (Complex.normSq (b i) : ℂ))) =
      (∑ i, u i * (Complex.normSq (b i) : ℂ)) * (q : ℂ)⁻¹ by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring]
  field_simp [hn]
  rw [hsum]
  ring

/-- For a regular elliptic diagonal with negative-line phase one, the product
of its phase gaps times the ball integral of the negative height power has a
bound depending only on the dimension and the excess exponent. -/
def HarrisEllipticOrbitalBallStatement : Prop :=
  ∀ (n : ℕ) (η : ℝ), 0 < η →
    ∃ K : ℝ, 0 < K ∧ ∀ u : Fin (n + 1) → ℂ, (∀ i, ‖u i‖ = 1) →
      (∀ i, u i ≠ 1) →
      ENNReal.ofReal ((∏ i, ‖1 - u i‖) * harrisCompactPhaseGapProduct u) *
        (∫⁻ b, ENNReal.ofReal (harrisRankOneSquaredHeight (harrisEllipticBallConjugate u b) ^
          (-(((n : ℝ) + 1 + η) / 2))) ∂ballMeasure (n + 1)) ≤ ENNReal.ofReal K

theorem harrisEllipticOrbitalBall : HarrisEllipticOrbitalBallStatement := by
  intro n η hη
  obtain ⟨K, hK, hbound⟩ := harrisEllipticWeightedOrbitalKernel_bound n η hη
  let c := Real.pi ^ (n + 1)
  let s := (n : ℝ) + 1 + η
  have hc : 0 < c := pow_pos Real.pi_pos _
  have hs : 0 < s := by dsimp [s]; positivity
  refine ⟨c * K, mul_pos hc hK, fun u hu hreg => ?_⟩
  let f (x : Fin (n + 1) → ℝ) := ENNReal.ofReal (‖1 + ∑ i, (1 - u i) * (x i : ℂ)‖ ^ (-s))
  have hp : ContinuousOn (fun x : ℝ => x ^ (-s)) ({0} : Set ℝ)ᶜ := by
    intro x hx
    exact (Real.continuousAt_rpow_const x (-s) (Or.inl hx)).continuousWithinAt
  have hf : Measurable f := (hp.measurable_of_countable_compl (by simp)).comp
    (continuous_const.add (continuous_finsetSum _ fun i _ =>
      continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i)))).norm.measurable
      |>.ennreal_ofReal
  have hb : ∀ᵐ b ∂ballMeasure (n + 1), b ∈ harrisNegativeBallSet (n + 1) := by
    rw [ae_iff]
    exact ballMeasure_compl
  have hi :
      (∫⁻ b, ENNReal.ofReal (harrisRankOneSquaredHeight (harrisEllipticBallConjugate u b) ^
        (-(s / 2))) ∂ballMeasure (n + 1)) ≤
      ∫⁻ b, f (affineSimplexToOrthant (fun i => Complex.normSq (b i))) ∂ballMeasure (n + 1) := by
    apply lintegral_mono_ae
    filter_upwards [hb] with b hb
    let a := harrisEllipticBallConjugate u b
    have ha := harrisEllipticBallConjugate_preserves hu hb
    have hn : 0 < Complex.normSq (a (Fin.last (n + 1)) (Fin.last (n + 1))) := by
      have h := sum_normSq_col_last ha
      linarith [Finset.sum_nonneg fun (i : Fin (n + 1)) (_ : i ∈ Finset.univ) =>
        Complex.normSq_nonneg (a i.castSucc (Fin.last (n + 1)))]
    have hl : Complex.normSq (a (Fin.last (n + 1)) (Fin.last (n + 1))) ≤
        harrisRankOneSquaredHeight a := by
      unfold harrisRankOneSquaredHeight
      exact (Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (a _ j)) (Finset.mem_univ _)).trans
        (Finset.single_le_sum (fun i _ => Finset.sum_nonneg (fun j _ => Complex.normSq_nonneg (a i j)))
          (Finset.mem_univ _))
    have h := Real.rpow_le_rpow_of_nonpos hn hl (by linarith : -(s / 2) ≤ 0)
    rw [Complex.normSq_eq_norm_sq, ← Real.rpow_natCast,
      ← Real.rpow_mul (norm_nonneg _), show (↑(2 : ℕ) : ℝ) * -(s / 2) = -s by push_cast; ring] at h
    exact ENNReal.ofReal_le_ofReal (h.trans_eq (by
      dsimp only [a]
      rw [harrisEllipticBallConjugate_last_last u hb]))
  rw [harrisBallRadialOrthant _ f hf] at hi
  refine (mul_le_mul_right hi _).trans ?_
  rw [← ENNReal.ofReal_pow Real.pi_pos.le, mul_left_comm, ENNReal.ofReal_mul hc.le]
  exact mul_le_mul_right (hbound u hu hreg) _

end Langlands.Shimura
