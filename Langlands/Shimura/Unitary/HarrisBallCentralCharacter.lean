import Langlands.Shimura.Unitary.HarrisBallDualLeviAction
import Langlands.Shimura.Unitary.HarrisBallUnitaryPolynomial

/-! # Scalar matrices in the dual Levi ball model -/

noncomputable section

open Matrix MeasureTheory
open Matrix.GeneralLinearGroup (scalar)
open Langlands.Representation.GLHighestWeight

set_option autoImplicit false

namespace Langlands.Representation.GLHighestWeight

theorem hwDegree_eq_sum_hwWeight {I : Type*} [Fintype I] {n : ℕ} (e : I → Fin n → ℕ) :
    hwDegree e = ∑ i, ∑ j, (hwWeight e i j : ℤ) := by
  classical
  unfold hwDegree hwWeight
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = ∑ m : Fin n, ∑ j : Fin n, if j ≤ m then (e i m : ℤ) else 0 := by
      apply Finset.sum_congr rfl
      intro m _
      have h : Finset.univ.filter (fun j : Fin n => j ≤ m) = Finset.Iic m := by
        ext j
        simp
      rw [← Finset.sum_filter, h]
      simp [Fin.card_Iic, mul_comm]
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [Finset.sum_filter]

end Langlands.Representation.GLHighestWeight

namespace Langlands.Shimura

variable {r : ℕ} (e : Fin r → ℕ) (s k : ℤ)

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ
local notation "F" => EuclideanSpace ℂ (Fin dim)

/-- The exponent of a simultaneous scalar on the positive block and the negative line. -/
def ballLeviDualScalarExponent : ℤ :=
  k - hwTwistDegree (fun _ : Unit => e) (fun _ => -s)

theorem ballLeviDualScalarExponent_eq_sum :
    ballLeviDualScalarExponent e s k =
      k + ∑ j : Fin r, (s - (hwWeight (fun _ : Unit => e) () j : ℤ)) := by
  rw [ballLeviDualScalarExponent, hwTwistDegree, hwDegree_eq_sum_hwWeight]
  simp [Finset.sum_sub_distrib]
  rw [max_eq_left (by positivity)]
  ring

theorem ballLeviDualHighestWeightMatrix_scalar (u : ℂˣ) :
    (ballLeviDualHighestWeightMatrix e s k (scalar (Fin r) u, u)).val =
      ((u ^ ballLeviDualScalarExponent e s k : ℂˣ) : ℂ) • (1 : N) := by
  change (((ballLeviHighestWeightMatrix e (-s) (-k) (scalar (Fin r) u, u))⁻¹).val)ᵀ = _
  rw [← map_inv, show (scalar (Fin r) u, u)⁻¹ = (scalar (Fin r) u⁻¹, u⁻¹) by
    simp only [Prod.inv_mk, map_inv]]
  change (((u⁻¹ ^ (-k) : ℂˣ) : ℂ) •
    (hwTwist (fun _ : Unit => e) (fun _ => -s) (fun _ => scalar (Fin r) u⁻¹)).val)ᵀ = _
  rw [hwTwist_scalar, _root_.inv_zpow, _root_.zpow_neg, inv_inv, _root_.inv_zpow,
    Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, ← Matrix.smul_one_eq_diagonal,
    Matrix.transpose_smul, Matrix.transpose_smul, Matrix.transpose_one, smul_smul,
    ← Units.val_mul, ← _root_.zpow_sub]
  rfl

private theorem scalar_block (u : ℂˣ) :
    ballLevi ((scalar (Fin r) u).val) (u : ℂ) = (u : ℂ) • (1 : A) := by
  have hpos : (scalar (Fin r) u).val = (u : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ) := by
    rw [Matrix.GeneralLinearGroup.coe_scalar, Matrix.scalar_apply, Matrix.smul_one_eq_diagonal]
  rw [hpos]
  ext i j
  refine Fin.lastCases ?_ (fun p => ?_) i <;> refine Fin.lastCases ?_ (fun q => ?_) j <;>
    simp [Matrix.one_apply, Fin.castSucc_ne_last, Ne.symm]

/-- A simultaneous scalar acts by its central character on the Euclidean fiber. -/
theorem ballLeviDualAction_scalar (u : ℂˣ) :
    (ballLeviDualAction e s k).toFun ((u : ℂ) • (1 : A)) =
      ((u ^ ballLeviDualScalarExponent e s k : ℂˣ) : ℂ) • (1 : F →L[ℂ] F) := by
  rw [← scalar_block u, ballLeviDualAction_apply_block, ballLeviDualHighestWeightMatrix_scalar,
    map_smul, ballLeviDualOperator_apply, mul_one, Units.mul_inv, map_one]

private theorem harrisBallCoordinates_scalar {t : ℂ} (ht : t ≠ 0) (z : Fin r → ℂ) :
    harrisBallCoordinates (t • (1 : A), z) = z := by
  funext i
  rw [harrisBallCoordinates_apply, ballDenom, Matrix.smul_mulVec, Matrix.one_mulVec]
  simp [ht, mul_div_cancel_left₀]

private theorem scalar_inv (u : ℂˣ) : ((u : ℂ) • (1 : A))⁻¹ = ((u⁻¹ : ℂˣ) : ℂ) • 1 :=
  Matrix.inv_eq_left_inv (by rw [Matrix.smul_mul, Matrix.mul_smul, mul_one, smul_smul,
    ← Units.val_mul, inv_mul_cancel, Units.val_one, one_smul])

private theorem ballCocycle_scalar (u : ℂˣ) {z : Fin r → ℂ}
    (hz : z ∈ harrisNegativeBallSet r) : ballCocycle ((u : ℂ) • (1 : A)) z = (u : ℂ) • 1 := by
  rw [ballCocycle, scalar_inv, harrisBallCoordinates_scalar (Units.ne_zero u⁻¹),
    Matrix.mul_smul, Matrix.smul_mul, mul_one,
    ballReflection_mul_self ((mem_harrisNegativeBallSet_iff z).mp hz)]

variable {I : Type} [DecidableEq I] (d : I)

/-- On the weighted polynomial closure a scalar at the distinguished place acts through
the same character as on the fiber. -/
theorem ballUnitaryPolynomialAction_dualLevi_scalar
    (hsk : (r : ℤ) + 1 ≤ k - s) (g : HarrisUnitaryGroup (r + 1) I d) (u : ℂˣ)
    (hg : ballUnitaryMatrix r d g = (u : ℂ) • 1)
    (v : ballPolynomialSpace (ballLeviDualSectionWeight e s k hsk)) :
    ballUnitaryPolynomialAction (d := d) (ballLeviDualSectionWeight e s k hsk)
        (ballLeviDualAction e s k) (isRegular_ballLeviDualAction e s k)
        (ballLeviDualSectionWeight_apply e s k hsk) g v =
      ((u ^ ballLeviDualScalarExponent e s k : ℂˣ) : ℂ) • v := by
  let τ := ballLeviDualAction e s k
  let c : ℂ := (u ^ ballLeviDualScalarExponent e s k : ℂˣ).val
  apply Subtype.ext
  rw [coe_ballUnitaryPolynomialAction]
  change ballInduced (ballUnitaryMatrix r d) harrisUnitaryMatrix_preserves_signature
    τ.stabilizerAction g (v : Lp F 2 (ballMeasure r)) = c • (v : Lp F 2 (ballMeasure r))
  apply Lp.ext
  have h := coeFn_ballInduced (ballUnitaryMatrix r d) harrisUnitaryMatrix_preserves_signature
    τ.stabilizerAction g (v : Lp F 2 (ballMeasure r))
  filter_upwards [h, ae_mem_harrisNegativeBallSet,
    Lp.coeFn_smul c (v : Lp F 2 (ballMeasure r))] with z hz hzB hs
  rw [hs, hz, hg, scalar_inv, harrisBallCoordinates_scalar (Units.ne_zero u⁻¹),
    ballCocycle_scalar u hzB]
  change τ.toFun ((u : ℂ) • (1 : A)) ((v : Lp F 2 (ballMeasure r)) z) = _
  rw [ballLeviDualAction_scalar]
  simp [c]

end Langlands.Shimura
