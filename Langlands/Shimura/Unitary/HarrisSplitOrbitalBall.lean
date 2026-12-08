import Langlands.Shimura.Unitary.HarrisSiegelLogarithmicMeasure
import Langlands.Shimura.Unitary.HarrisBallCartan

/-! # The last matrix entry of a split orbital conjugate -/

noncomputable section

open Matrix
open scoped BigOperators

set_option autoImplicit false

namespace Langlands.Shimura

variable {n : ℕ}

local notation "V" => (Fin (n + 1) → ℂ)
local notation "W" => (Fin n → ℂ)
local notation "A" => Matrix (Fin (n + 2)) (Fin (n + 2)) ℂ
local notation "lastIndex" => Fin.last (n + 1)

/-- In the first and last coordinates the matrix has the split boost block.
The remaining coordinates carry the compact phases. -/
def harrisSplitBallNormalMatrix (u : W) (t : ℝ) : A :=
  let c : ℂ := Real.cosh t
  let s : ℂ := Real.sinh t
  Matrix.diagonal (Fin.snoc (Fin.cons c u) c) +
    (Matrix.single 0 lastIndex s + Matrix.single lastIndex 0 s)

/-- Conjugate the split normal matrix by the reflection representing a point
of the negative-line ball. -/
def harrisSplitBallConjugate (u : W) (t : ℝ) (b : V) : A :=
  ballReflection b * harrisSplitBallNormalMatrix u t * ballReflection b

private theorem splitCoordinates_normSq {b : V} (hb : b ∈ harrisNegativeBallSet (n + 1))
    (i : Fin n) :
    Complex.normSq ((harrisSiegelLogarithmicCoordinates (harrisBallToSiegel b)).2.2 i) =
      Complex.normSq (b i.succ) / (1 - harrisBallNormSq b) := by
  have hden : 1 - b 0 ≠ 0 := by
    intro heq
    have h := (normSq_le_ballNormSq b 0).trans_lt hb
    rw [(sub_eq_zero.mp heq).symm, Complex.normSq_one] at h
    exact (lt_irrefl _) h
  let h := harrisSiegelHeight (harrisBallToSiegel b)
  have hh : 0 < h := harrisBallToSiegel_mem hb
  have hdenSq := (Complex.normSq_pos.mpr hden).ne'
  have hp : h * Complex.normSq (1 - b 0) = 1 - harrisBallNormSq b :=
    harrisSiegelHeight_ballToSiegel hden
  change Complex.normSq ((Real.sqrt h)⁻¹ • harrisBallToSiegel b i.succ) = _
  rw [harrisBallToSiegel_succ, Complex.real_smul, map_mul, map_div₀, Complex.normSq_ofReal,
    ← mul_inv, ← sq, Real.sq_sqrt hh.le, ← hp]
  field_simp [hh.ne', hdenSq]

private theorem splitCoordinates_im {b : V} (hb : b ∈ harrisNegativeBallSet (n + 1)) :
    (harrisSiegelLogarithmicCoordinates (harrisBallToSiegel b)).2.1 =
      (b 0).im / (1 - harrisBallNormSq b) := by
  have hden : 1 - b 0 ≠ 0 := by
    intro heq
    have h := (normSq_le_ballNormSq b 0).trans_lt hb
    rw [(sub_eq_zero.mp heq).symm, Complex.normSq_one] at h
    exact (lt_irrefl _) h
  let h := harrisSiegelHeight (harrisBallToSiegel b)
  have hh : 0 < h := harrisBallToSiegel_mem hb
  have hdenSq := (Complex.normSq_pos.mpr hden).ne'
  have hp : h * Complex.normSq (1 - b 0) = 1 - harrisBallNormSq b :=
    harrisSiegelHeight_ballToSiegel hden
  change (harrisBallToSiegel b 0).im / (2 * h) = _
  rw [harrisBallToSiegel_zero, Complex.div_im, ← hp]
  simp only [Complex.add_im, Complex.sub_im, Complex.one_im, zero_add, zero_sub,
    Complex.add_re, Complex.sub_re, Complex.one_re]
  field_simp [hdenSq, hh.ne']
  ring

private theorem reflection_diagonal_last (d : Fin (n + 2) → ℂ) {b : V}
    (hb : harrisBallNormSq b < 1) :
    (ballReflection b * Matrix.diagonal d * ballReflection b) lastIndex lastIndex =
      (d lastIndex - ∑ i : Fin (n + 1), d i.castSucc * (Complex.normSq (b i) : ℂ)) /
        ((1 - harrisBallNormSq b : ℝ) : ℂ) := by
  let q : ℂ := ((1 - harrisBallNormSq b : ℝ) : ℂ)
  have hsq : (ballHeight b : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, ballHeight_sq hb]
  rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [Matrix.mul_diagonal, ballReflection_last_last hb, ballReflection_last_castSucc hb,
    ballReflection_castSucc_last hb]
  have hterm (i : Fin (n + 1)) :
      star (b i) / (ballHeight b : ℂ) * d i.castSucc * (-b i / (ballHeight b : ℂ)) =
        -(d i.castSucc * (Complex.normSq (b i) : ℂ)) / q := by
    rw [← hsq, Complex.normSq_eq_conj_mul_self]
    change _ = -(d i.castSucc * (star (b i) * b i)) / (ballHeight b : ℂ) ^ 2
    simp only [div_eq_mul_inv]
    ring
  simp_rw [hterm]
  rw [show (-1 / (ballHeight b : ℂ)) * d lastIndex * (-1 / (ballHeight b : ℂ)) = d lastIndex / q by
    rw [← hsq]
    simp only [div_eq_mul_inv]
    ring, ← Finset.sum_div, Finset.sum_neg_distrib, neg_div, neg_add_eq_sub, ← sub_div]

private theorem reflection_single_last (i j : Fin (n + 2)) (x : ℂ) (b : V) :
    (ballReflection b * Matrix.single i j x * ballReflection b) lastIndex lastIndex =
      ballReflection b lastIndex i * x * ballReflection b j lastIndex := by
  let R : A := ballReflection b
  rw [Matrix.mul_apply]
  calc
    ∑ k, (R * Matrix.single i j x) lastIndex k * R k lastIndex =
        (R * Matrix.single i j x) lastIndex j * R j lastIndex := by
      apply Finset.sum_eq_single j
      · intro k _ hkj
        rw [Matrix.mul_single_apply_of_ne x i j lastIndex k hkj R, zero_mul]
      · simp
    _ = _ := by rw [Matrix.mul_single_apply_same]

/-- For the split block with expanding and contracting eigenvalues \(e^t\) and
\(e^{-t}\), the last entry of the ball conjugate is affine in the squared
normalized transverse coordinates and the normalized imaginary coordinate. -/
def HarrisSplitOrbitalBallStatement : Prop :=
  ∀ (n : ℕ) (u : Fin n → ℂ) (t : ℝ) (b : Fin (n + 1) → ℂ),
    b ∈ harrisNegativeBallSet (n + 1) →
    let p := harrisSiegelLogarithmicCoordinates (harrisBallToSiegel b)
    harrisSplitBallConjugate u t b (Fin.last (n + 1)) (Fin.last (n + 1)) =
      (Real.cosh t : ℂ) + ∑ i, ((Real.cosh t : ℂ) - u i) * (Complex.normSq (p.2.2 i) : ℂ) +
        ((2 * Real.sinh t * p.2.1 : ℝ) : ℂ) * Complex.I

theorem harrisSplitOrbitalBall : HarrisSplitOrbitalBallStatement := by
  intro n u t b hb
  have hb' : harrisBallNormSq b < 1 := hb
  have hh := ballHeight_pos hb'
  have hq : 0 < 1 - harrisBallNormSq b := sub_pos.mpr hb'
  let q : ℂ := ((1 - harrisBallNormSq b : ℝ) : ℂ)
  have hq' : q ≠ 0 := Complex.ofReal_ne_zero.mpr hq.ne'
  have hsq : (ballHeight b : ℂ) ^ 2 = q := by
    rw [← Complex.ofReal_pow, ballHeight_sq hb']
  dsimp only [harrisSplitBallConjugate, harrisSplitBallNormalMatrix]
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.add_apply, reflection_diagonal_last _ hb',
    reflection_single_last, Fin.snoc_last, Fin.snoc_castSucc, Fin.sum_univ_succ,
    Fin.cons_zero, Fin.cons_succ, splitCoordinates_normSq hb, splitCoordinates_im hb]
  have h0r : ballReflection b (Fin.last (n + 1)) 0 = star (b 0) / ballHeight b :=
    ballReflection_last_castSucc hb' 0
  have h0c : ballReflection b 0 (Fin.last (n + 1)) = -b 0 / ballHeight b :=
    ballReflection_castSucc_last hb' 0
  rw [h0r, h0c, ballReflection_last_last hb']
  have hoff :
      star (b 0) / (ballHeight b : ℂ) * (Real.sinh t : ℂ) * (-1 / (ballHeight b : ℂ)) +
          (-1 / (ballHeight b : ℂ)) * (Real.sinh t : ℂ) * (-b 0 / (ballHeight b : ℂ)) =
        (Real.sinh t : ℂ) * (b 0 - star (b 0)) / q := by
    rw [← hsq]
    simp only [div_eq_mul_inv]
    ring
  rw [hoff, show b 0 - star (b 0) = (2 * (b 0).im : ℝ) * Complex.I from Complex.sub_conj _]
  push_cast
  simp only [← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
  have hqEq : q = 1 - (harrisBallNormSq b : ℂ) := by simp [q]
  rw [← hqEq]
  have hsum : q = 1 - ((Complex.normSq (b 0) : ℂ) +
      ∑ i : Fin n, (Complex.normSq (b i.succ) : ℂ)) := by
    simp [q, harrisBallNormSq, Fin.sum_univ_succ]
  have hsumU :
      (∑ i : Fin n, ((Real.cosh t : ℂ) - u i) * (Complex.normSq (b i.succ) / q)) =
        ((Real.cosh t : ℂ) * (∑ i : Fin n, (Complex.normSq (b i.succ) : ℂ)) -
          ∑ i : Fin n, u i * (Complex.normSq (b i.succ) : ℂ)) / q := by
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div]
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hsumU]
  field_simp [hq']
  rw [hsum]
  ring

end Langlands.Shimura
