import Langlands.Shimura.Unitary.HarrisBallCartan
import Langlands.Shimura.Unitary.HarrisSiegelLogarithmicMeasure
import Batteries.Tactic.OpenPrivate

/-! # The split action in logarithmic coordinates on the Harris ball -/

noncomputable section

open Matrix

set_option autoImplicit false

namespace Langlands.Shimura

open private siegelMatrix_mulVec_apply from Langlands.Shimura.Unitary.HarrisBallSiegelMeasure

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "V" => (Fin (n + 1) → ℂ)
local notation "N" => (Fin (n + 2) → ℂ)
local notation "B" => HarrisNegativeBall (n + 1)
local notation "b" => Fin.last (n + 1)
local notation "g" => harrisBallBoost I d n
local notation "v" => harrisUnitaryMatrix (n := n + 2) (I := I) (d := d)

private theorem zero_ne_last : (0 : Fin (n + 2)) ≠ b := by
  simp [Fin.ext_iff]

private theorem boost_mulVec (s : ℝ) (x : N) (i : Fin (n + 2)) :
    (v (g s) d *ᵥ x) i =
      if i = 0 then (Real.cosh s : ℂ) * x 0 + (Real.sinh s : ℂ) * x b
      else if i = b then (Real.cosh s : ℂ) * x b + (Real.sinh s : ℂ) * x 0
      else x i := by
  rw [harrisBallBoost_matrix_distinguished]
  by_cases hi : i = 0
  · subst i
    simp [add_mulVec, single_mulVec, mulVec_diagonal]
  by_cases hj : i = b
  · subst i
    simp [add_mulVec, single_mulVec, mulVec_diagonal]
  · simp [add_mulVec, single_mulVec, mulVec_diagonal, hi, hj]

private theorem siegel_mulVec_boost (s : ℝ) (x : N) (i : Fin (n + 2)) :
    (harrisSiegelMatrix n *ᵥ (v (g s) d *ᵥ x)) i =
      (if i = 0 then (Real.exp s : ℂ) else if i = b then (Real.exp (-s) : ℂ) else 1) *
        (harrisSiegelMatrix n *ᵥ x) i := by
  rw [siegelMatrix_mulVec_apply, siegelMatrix_mulVec_apply]
  simp only [boost_mulVec, zero_ne_last, Ne.symm zero_ne_last, ite_false]
  by_cases hi : i = 0
  · subst i
    simp only [zero_ne_last, ite_false, sub_zero]
    rw [← Real.cosh_add_sinh]
    push_cast
    ring
  by_cases hj : i = b
  · subst i
    simp only [hi, ite_false, add_zero]
    rw [← Real.cosh_sub_sinh]
    push_cast
    ring
  · simp [hi, hj]

/-- In the Siegel coordinates the split subgroup dilates the first complex
coordinate by `exp (2 * s)` and each transverse coordinate by `exp s`. -/
def HarrisSiegelBoostActionStatement : Prop :=
  ∀ (s : ℝ) (z : B),
    harrisBallToSiegel (g s • z).val =
      Fin.cons ((Real.exp (2 * s) : ℂ) * harrisBallToSiegel z.val 0)
        (fun i => (Real.exp s : ℂ) * harrisBallToSiegel z.val i.succ)

theorem harrisSiegelBoostAction :
    HarrisSiegelBoostActionStatement (n := n) (I := I) (d := d) := by
  intro s z
  have hdom : (v (g s) d, z.val) ∈ harrisBallCoordinateDomain (n + 1) :=
    harrisBallAction_mem_coordinateDomain (g s) z
  have hpoint : harrisBallToSiegel (g s • z).val =
      harrisBallCoordinates (harrisSiegelMatrix n * v (g s) d, z.val) := by
    rw [harrisBallToSiegel, harrisBall_smul_val, ← harrisBallCoordinates_mul hdom]
  change harrisBallToSiegel (g s • z).val = _
  rw [hpoint]
  funext i
  have hneg : (Real.exp (-s) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hs : (Real.exp (-s) : ℂ) * (Real.exp s : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero, Complex.ofReal_one]
  have h2s : (Real.exp (-s) : ℂ) * (Real.exp (2 * s) : ℂ) = (Real.exp s : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hquot (c x y : ℂ) :
      ((Real.exp (-s) : ℂ) * c) * x / ((Real.exp (-s) : ℂ) * y) = c * (x / y) := by
    rw [mul_assoc, mul_div_mul_left _ _ hneg, ← mul_div_assoc]
  simp only [harrisBallCoordinates_apply, ballDenom, ← mulVec_mulVec, siegel_mulVec_boost,
    Ne.symm zero_ne_last, ite_false, ite_true]
  refine Fin.cases ?_ (fun j => ?_) i
  · simp only [Fin.cons_zero, Fin.castSucc_zero', ite_true, harrisBallToSiegel,
      harrisBallCoordinates_apply, ballDenom]
    rw [← hquot, h2s]
  · have hj : (j.succ.castSucc : Fin (n + 2)) ≠ 0 := by simp [Fin.ext_iff]
    rw [Fin.cons_succ, ite_eq_right hj, ite_eq_right (Fin.castSucc_ne_last _)]
    simp only [harrisBallToSiegel, harrisBallCoordinates_apply, ballDenom]
    rw [← hquot, hs]

private theorem siegelHeight_dilate (s : ℝ) (w : V) :
    harrisSiegelHeight (Fin.cons ((Real.exp (2 * s) : ℂ) * w 0)
      (fun i => (Real.exp s : ℂ) * w i.succ)) =
      Real.exp (2 * s) * harrisSiegelHeight w := by
  have hs : Real.exp s * Real.exp s = Real.exp (2 * s) := by
    rw [← Real.exp_add, two_mul]
  simp only [harrisSiegelHeight, Fin.cons_zero, Fin.cons_succ, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.normSq_mul, Complex.normSq_ofReal, hs,
    ← Finset.mul_sum, mul_sub]

/-- The split action is translation in the logarithmic height. The normalized
imaginary and transverse coordinates are fixed. -/
def HarrisSiegelLogarithmicBoostActionStatement : Prop :=
  ∀ (s : ℝ) (z : B),
    let c := harrisSiegelLogarithmicCoordinates (harrisBallToSiegel z.val)
    harrisSiegelLogarithmicCoordinates (harrisBallToSiegel (g s • z).val) =
      (s + c.1, c.2)

theorem harrisSiegelLogarithmicBoostAction :
    HarrisSiegelLogarithmicBoostActionStatement (n := n) (I := I) (d := d) := by
  intro s z
  let w := harrisBallToSiegel z.val
  have hh : 0 < harrisSiegelHeight w := harrisBallToSiegel_mem z.property
  have h2 : Real.exp (2 * s) = Real.exp s ^ 2 := by rw [pow_two, ← Real.exp_add, two_mul]
  have hsqrt : Real.sqrt (Real.exp (2 * s) * harrisSiegelHeight w) =
      Real.exp s * Real.sqrt (harrisSiegelHeight w) := by
    rw [Real.sqrt_mul (Real.exp_nonneg (2 * s)), h2, Real.sqrt_sq (Real.exp_nonneg s)]
  rw [harrisSiegelBoostAction s z]
  change harrisSiegelLogarithmicCoordinates (Fin.cons ((Real.exp (2 * s) : ℂ) * w 0)
    (fun i => (Real.exp s : ℂ) * w i.succ)) =
      (s + (harrisSiegelLogarithmicCoordinates w).1, (harrisSiegelLogarithmicCoordinates w).2)
  unfold harrisSiegelLogarithmicCoordinates
  rw [siegelHeight_dilate]
  apply Prod.ext
  · simp only [Real.log_mul (Real.exp_pos _).ne' hh.ne', Real.log_exp]
    ring
  · apply Prod.ext
    · simp only [Fin.cons_zero, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, add_zero]
      have hs := (Real.exp_pos (2 * s)).ne'
      field_simp
    · funext i
      simp only [hsqrt, Pi.smul_apply, Fin.cons_succ, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_mul]
      have he : (Real.exp s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
      have hr : (Real.sqrt (harrisSiegelHeight w) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hh).ne'
      field_simp [he, hr]

end Langlands.Shimura
