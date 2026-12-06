import Langlands.Shimura.Unitary.HarrisBallLeviHighestWeight
import Langlands.Algebra.UnitaryDiscriminant.Lifts
import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-! # The contragredient highest-weight model on the Harris ball Levi -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix Langlands.Representation.GLHighestWeight

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ
local notation "P" => MvPolynomial (BallLeviVariable r) ℂ

/-- The dual polynomial model on the positive block, with determinant exponent `s` and
negative scalar exponent `k`. -/
def ballLeviDualHighestWeightMatrix : (Mˣ × ℂˣ) →* Nˣ :=
  Langlands.UnitaryDiscriminant.invTranspose.comp (ballLeviHighestWeightMatrix e (-s) (-k))

/-- The polynomial part of the dual matrix action only uses the inverse positive block. -/
theorem ballLeviDualHighestWeightMatrix_val (g : Mˣ) (z : ℂˣ) :
    (ballLeviDualHighestWeightMatrix e s k (g, z)).val =
      (((z ^ k : ℂˣ) : ℂ) * (((Matrix.GeneralLinearGroup.det g) ^ s : ℂˣ) : ℂ)) •
        (hwEval (fun _ : Unit => e) (fun _ => (g⁻¹ : Mˣ).val))ᵀ := by
  change ((ballLeviHighestWeightMatrix e (-s) (-k) (g, z))⁻¹.val)ᵀ = _
  rw [← map_inv, show (g, z)⁻¹ = (g⁻¹, z⁻¹) from rfl, ballLeviHighestWeightMatrix_val, map_inv,
    _root_.inv_zpow, _root_.inv_zpow, _root_.zpow_neg, _root_.zpow_neg, inv_inv, inv_inv,
    Matrix.transpose_smul]

private def swapLeviVariables : BallLeviVariable r → BallLeviVariable r :=
  Sum.elim Sum.inr Sum.inl

/-- The dual matrix is polynomial in the Levi entries and their inverse entries. Its coordinate
polynomials are the transposes of those for the original action with the variables exchanged. -/
def ballLeviDualHighestWeightPolynomials : Matrix (Fin dim) (Fin dim) P :=
  ((ballLeviHighestWeightPolynomials e (-s) (-k)).map (MvPolynomial.rename swapLeviVariables))ᵀ

/-- Evaluation in the Levi block coordinates gives the dual highest-weight matrix. -/
theorem eval_ballLeviDualHighestWeightPolynomials (g : Mˣ) (z : ℂˣ) :
    (ballLeviDualHighestWeightPolynomials e s k).map
      (MvPolynomial.eval (ballLeviEntries (ballLevi (g : M) (z : ℂ)))) =
      (ballLeviDualHighestWeightMatrix e s k (g, z)).val := by
  let a := ballLevi (g : M) (z : ℂ)
  let b := ballLevi (g⁻¹ : Mˣ).val (z⁻¹ : ℂˣ).val
  have hab : ballLeviEntries a ∘ swapLeviVariables = ballLeviEntries b := by
    have hinv : a⁻¹ = b := ballLevi_inv g z
    have hinv' : b⁻¹ = a := by
      exact ballLevi_inv (g⁻¹) (z⁻¹) |>.trans (by rw [inv_inv, inv_inv])
    funext j
    cases j with
    | inl j => change a⁻¹ j.1 j.2 = b j.1 j.2; rw [hinv]
    | inr j => change a j.1 j.2 = b⁻¹ j.1 j.2; rw [hinv']
  have he := eval_ballLeviHighestWeightPolynomials e (-s) (-k) g⁻¹ z⁻¹
  change (ballLeviHighestWeightPolynomials e (-s) (-k)).map
    (MvPolynomial.eval (ballLeviEntries b)) = _ at he
  have h := congrArg Matrix.transpose he
  change _ = ((ballLeviHighestWeightMatrix e (-s) (-k) (g⁻¹, z⁻¹)).val)ᵀ at h
  have hf : (ballLeviDualHighestWeightMatrix e s k (g, z)).val =
      ((ballLeviHighestWeightMatrix e (-s) (-k) (g⁻¹, z⁻¹)).val)ᵀ := by
    change ((ballLeviHighestWeightMatrix e (-s) (-k) (g, z))⁻¹.val)ᵀ = _
    rw [← map_inv]
    rfl
  rw [hf, ← h]
  ext i j
  change MvPolynomial.eval (ballLeviEntries a)
    (MvPolynomial.rename swapLeviVariables (ballLeviHighestWeightPolynomials e (-s) (-k) j i)) = _
  rw [MvPolynomial.eval_rename, hab]
  rfl

/-! ## The inverse positive block of the ball trivialization -/

/-- The positive block of the inverse ball trivialization, defined by a formula without a
singular denominator on the closed ball. -/
def ballTrivializationInverseBlock (z : Fin r → ℂ) : M :=
  1 - ((1 + (ballHeight z : ℂ))⁻¹) • Matrix.vecMulVec z (star z)

/-- The inverse positive block extends continuously to the closed ball. -/
theorem continuous_ballTrivializationInverseBlock : Continuous (ballTrivializationInverseBlock (r := r)) := by
  have hh : Continuous (fun z : Fin r → ℂ => (ballHeight z : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub continuous_harrisBallNormSq))
  have hi : Continuous (fun z : Fin r → ℂ => (1 + (ballHeight z : ℂ))⁻¹) := by
    apply (continuous_const.add hh).inv₀
    intro z
    change 1 + (ballHeight z : ℂ) ≠ 0
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by unfold ballHeight; positivity)
  apply continuous_pi
  intro i
  apply continuous_pi
  intro j
  have hc : Continuous (fun _ : Fin r → ℂ => (1 : M) i j) := continuous_const
  change Continuous (fun z : Fin r → ℂ =>
    (1 : M) i j - (1 + (ballHeight z : ℂ))⁻¹ * (z i * star (z j)))
  exact hc.sub (hi.mul ((continuous_apply i).mul (continuous_star.comp (continuous_apply j))))

/-- The determinant of the inverse positive block equals the height. -/
theorem det_ballTrivializationInverseBlock {z : Fin r → ℂ} (hz : harrisBallNormSq z < 1) :
    (ballTrivializationInverseBlock z).det = (ballHeight z : ℂ) := by
  let a := (1 + (ballHeight z : ℂ))⁻¹
  have ha : 1 + (ballHeight z : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add]
    exact Complex.ofReal_ne_zero.mpr (by unfold ballHeight; positivity)
  have he : ballTrivializationInverseBlock z =
      1 + Matrix.replicateCol Unit (-a • z) * Matrix.replicateRow Unit (star z) := by
    ext i j
    simp [ballTrivializationInverseBlock, a, Matrix.mul_apply, Matrix.vecMulVec_apply, sub_eq_add_neg,
      mul_assoc]
  rw [he, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have hdot : star z ⬝ᵥ (-a • z) = -a * (harrisBallNormSq z : ℂ) := by
    rw [dotProduct_smul, smul_eq_mul]
    congr 1
    simp only [dotProduct, Pi.star_apply, harrisBallNormSq, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun i _ => (Complex.normSq_eq_conj_mul_self).symm
  rw [hdot]
  have hh : (harrisBallNormSq z : ℂ) = 1 - (ballHeight z : ℂ) ^ 2 := by
    exact_mod_cast (show harrisBallNormSq z = 1 - ballHeight z ^ 2 by rw [ballHeight_sq hz]; ring)
  rw [hh]
  dsimp only [a]
  field_simp
  ring

/-- The inverse trivialization has the stated positive block and negative scalar coordinate. -/
theorem inv_ballLeviTrivialization {z : Fin r → ℂ} (hz : harrisBallNormSq z < 1) :
    (ballLeviTrivialization z)⁻¹ = ballLevi (ballTrivializationInverseBlock z) (-1 / ballHeight z) := by
  exact (Matrix.inv_eq_left_inv (ballLeviFactor_ballReflection_zero_mul_self hz)).trans
    (ballLeviFactor_ballReflection_zero hz)

/-- In the dual Levi model the dependence on the height is a scalar, and the polynomial
evaluation uses the positive block that extends to the closed ball. -/
theorem ballLeviDualHighestWeightMatrix_trivialization (g : Mˣ) (z : ℂˣ) (x : Fin r → ℂ)
    (hx : harrisBallNormSq x < 1) (hg : ballLevi (g : M) (z : ℂ) = ballLeviTrivialization x) :
    (ballLeviDualHighestWeightMatrix e s k (g, z)).val =
      (((-1 : ℂ) ^ k) * (ballHeight x : ℂ) ^ (k - s)) •
        (hwEval (fun _ : Unit => e) (fun _ => ballTrivializationInverseBlock x))ᵀ := by
  have hi := inv_ballLeviTrivialization hx
  rw [← hg, ballLevi_inv] at hi
  have hp : (g⁻¹ : Mˣ).val = ballTrivializationInverseBlock x := by
    ext i j
    simpa only [ballLevi_castSucc_castSucc] using congrFun₂ hi i.castSucc j.castSucc
  have hz : (z : ℂ) = -(ballHeight x : ℂ) := by
    have h := hg.trans (ballLeviFactor_ballReflection_self hx)
    simpa only [ballLevi_last_last] using congrFun₂ h (Fin.last r) (Fin.last r)
  have hd : (Matrix.GeneralLinearGroup.det g : ℂ) = (ballHeight x : ℂ)⁻¹ := by
    have h := congrArg Matrix.det hp
    rw [det_ballTrivializationInverseBlock hx] at h
    have h' : (g⁻¹ : Mˣ).val.det = (Matrix.GeneralLinearGroup.det g : ℂ)⁻¹ := by
      change (Matrix.GeneralLinearGroup.det (g⁻¹ : Mˣ) : ℂ) = _
      rw [map_inv, Units.val_inv_eq_inv_val]
    rw [h] at h'
    simpa only [inv_inv] using (congrArg (fun c : ℂ => c⁻¹) h').symm
  have hh : (ballHeight x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ballHeight_pos hx).ne'
  rw [ballLeviDualHighestWeightMatrix_val, hp, Units.val_zpow_eq_zpow_val, Units.val_zpow_eq_zpow_val,
    hz, hd, show -(ballHeight x : ℂ) = -1 * (ballHeight x : ℂ) by simp,
    mul_zpow, _root_.inv_zpow, ← _root_.zpow_neg, mul_assoc,
    ← zpow_add₀ hh, sub_eq_add_neg]

end Langlands.Shimura
