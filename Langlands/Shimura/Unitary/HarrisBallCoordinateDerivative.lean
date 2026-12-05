import Langlands.Shimura.Unitary.HarrisBallClosedAction
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! # Derivatives of the fractional coordinates in the uniform norm -/

noncomputable section

open Matrix Fin

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "D" => HarrisClosedBall r
local notation "Q" => C(D, ℂ)
local notation "J" => signatureMatrix (r + 1) r

/-- Row evaluation of the affine column `(z, 1)` on the closed ball. -/
def ballAffineCoordinate (a : A) (i : Fin (r + 1)) : Q :=
  ∑ j : Fin (r + 1), a i j • Fin.lastCases (1 : Q) ballCoordinate j

theorem ballAffineCoordinate_apply (a : A) (i : Fin (r + 1)) (z : D) :
    ballAffineCoordinate a i z = (a *ᵥ ballColumn z.val) i := by
  simp [ballAffineCoordinate, mulVec, dotProduct, Fin.sum_univ_castSucc, ballCoordinate]

@[simp] theorem ballAffineCoordinate_neg (a : A) (i : Fin (r + 1)) :
    ballAffineCoordinate (-a) i = -ballAffineCoordinate a i := by
  simp [ballAffineCoordinate, Finset.sum_neg_distrib]

private theorem ballAffineCoordinate_one_last :
    ballAffineCoordinate (1 : A) (last r) = 1 := by
  ext z
  simp [ballAffineCoordinate_apply]

private theorem ballAffineCoordinate_one_castSucc (i : Fin r) :
    ballAffineCoordinate (1 : A) i.castSucc = ballCoordinate i := by
  ext z
  simp [ballAffineCoordinate_apply, ballCoordinate]

theorem hasDerivAt_ballAffineCoordinate {a : ℝ → A} {X : A}
    (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0) (i : Fin (r + 1)) :
    HasDerivAt (fun t => ballAffineCoordinate (a t) i) (ballAffineCoordinate X i) 0 := by
  let c : Fin (r + 1) → Q := Fin.lastCases 1 (fun k : Fin r => ballCoordinate k)
  change HasDerivAt (fun t => ∑ j, a t i j • c j) (∑ j, X i j • c j) 0
  exact HasDerivAt.fun_sum fun j _ => (ha i j).smul_const (c j)

private theorem ballAffineCoordinate_last_isUnit {a : A} (ha : star a * J * a = J) :
    IsUnit (ballAffineCoordinate a (last r)) := by
  let d := ballAffineCoordinate a (last r)
  have hd (z : D) : d z ≠ 0 := by
    change ballAffineCoordinate a (last r) z ≠ 0
    rw [ballAffineCoordinate_apply]
    exact ballDenom_ne_zero_on_closedBall ha z.property
  let inv : Q := ⟨fun z => (d z)⁻¹, d.continuous.inv₀ hd⟩
  exact ⟨⟨d, inv, by ext z; exact mul_inv_cancel₀ (hd z),
    by ext z; exact inv_mul_cancel₀ (hd z)⟩, rfl⟩

private theorem inverse_ballAffineCoordinate_last_apply {a : A} (ha : star a * J * a = J)
    (z : D) : (Ring.inverse (ballAffineCoordinate a (last r))) z = (ballDenom a z.val)⁻¹ := by
  have h := congrArg (fun f : Q => f z)
    (Ring.mul_inverse_cancel _ (ballAffineCoordinate_last_isUnit ha))
  simp only [ContinuousMap.mul_apply, ContinuousMap.one_apply, ballAffineCoordinate_apply] at h
  apply mul_left_cancel₀ (ballDenom_ne_zero_on_closedBall ha z.property)
  exact h.trans (mul_inv_cancel₀ (ballDenom_ne_zero_on_closedBall ha z.property)).symm

private theorem hasDerivAt_inverse_ballAffineCoordinate_last {a : ℝ → A} {X : A}
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0) :
    HasDerivAt (fun t => Ring.inverse (ballAffineCoordinate (a t) (last r)))
      (-ballAffineCoordinate X (last r)) 0 := by
  have h := hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : Qˣ)
  have hd0 : ballAffineCoordinate (a 0) (last r) = 1 := by
    rw [h0, ballAffineCoordinate_one_last]
  simpa [Function.comp_def, ContinuousLinearMap.mulLeftRight_apply] using
    h.comp_hasDerivAt_of_eq 0 (hasDerivAt_ballAffineCoordinate ha (last r)) hd0.symm

/-- The derivative of the fractional coordinates at the identity matrix. -/
def ballCoordinateTangent (X : A) (i : Fin r) : Q :=
  ballAffineCoordinate X i.castSucc - ballCoordinate i * ballAffineCoordinate X (last r)

theorem hasDerivAt_ballClosedCoordinates_entry {a : ℝ → A} {X : A}
    (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0) (i : Fin r) :
    HasDerivAt (fun t => (ballCoordinate i).comp (ballClosedCoordinates (hm t)))
      (ballCoordinateTangent X i) 0 := by
  have h := (hasDerivAt_ballAffineCoordinate ha i.castSucc).fun_mul
    (hasDerivAt_inverse_ballAffineCoordinate_last h0 ha)
  have h' : HasDerivAt (fun t => ballAffineCoordinate (a t) i.castSucc *
      Ring.inverse (ballAffineCoordinate (a t) (last r))) (ballCoordinateTangent X i) 0 := by
    simpa [h0, ballAffineCoordinate_one_last, ballAffineCoordinate_one_castSucc,
      ballCoordinateTangent, sub_eq_add_neg] using h
  apply h'.congr_of_eventuallyEq
  filter_upwards [] with t
  ext z
  simp [ballCoordinate, ballClosedCoordinates, harrisBallCoordinates_apply, div_eq_mul_inv,
    ballAffineCoordinate_apply, inverse_ballAffineCoordinate_last_apply (hm t)]

/-! ## Levi factors -/

/-- The derivative of the Levi factor at the identity, in the uniform norm. -/
def ballLeviTangentEntry (X : A) (i j : Fin (r + 1)) : Q :=
  Fin.lastCases (Fin.lastCases (ballAffineCoordinate X (last r)) (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' =>
      algebraMap ℂ Q (X i'.castSucc j'.castSucc) -
        ballCoordinate i' * algebraMap ℂ Q (X (last r) j'.castSucc)) j) i

@[simp] theorem ballLeviTangentEntry_neg (X : A) (i j : Fin (r + 1)) :
    ballLeviTangentEntry (-X) i j = -ballLeviTangentEntry X i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [ballLeviTangentEntry, sub_eq_add_neg, add_comm]

private theorem hasDerivAt_algebraMap {f : ℝ → ℂ} {f' : ℂ} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun t => algebraMap ℂ Q (f t)) (algebraMap ℂ Q f') 0 := by
  simpa only [Algebra.algebraMap_eq_smul_one] using hf.smul_const (1 : Q)

theorem hasDerivAt_ballClosedLeviFactorEntry {a : ℝ → A} {X : A}
    (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (i j : Fin (r + 1)) :
    HasDerivAt (fun t => ballClosedLeviFactorEntry (hm t) i j)
      (ballLeviTangentEntry X i j) 0 := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      simp only [ballLeviTangentEntry, Fin.lastCases_last]
      apply (hasDerivAt_ballAffineCoordinate ha (last r)).congr_of_eventuallyEq
      filter_upwards [] with t
      ext z
      simp [ballAffineCoordinate_apply, ballClosedLeviFactorEntry_apply, ballLeviFactor, ballDenom]
    | cast j =>
      simpa [ballClosedLeviFactorEntry, ballLeviTangentEntry] using hasDerivAt_const 0 (0 : Q)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simpa [ballClosedLeviFactorEntry, ballLeviTangentEntry] using hasDerivAt_const 0 (0 : Q)
    | cast j =>
      have hcoord0 : (ballCoordinate i).comp (ballClosedCoordinates (hm 0)) = ballCoordinate i := by
        ext z
        simp [ballCoordinate, ballClosedCoordinates, h0]
      have hentry0 : a 0 (last r) j.castSucc = 0 := by
        rw [h0, Matrix.one_apply_ne (Fin.castSucc_ne_last j).symm]
      have hp := (hasDerivAt_ballClosedCoordinates_entry hm h0 ha i).fun_mul
        (hasDerivAt_algebraMap (r := r) (ha (last r) j.castSucc))
      simpa [ballClosedLeviFactorEntry, ballLeviTangentEntry, hcoord0, hentry0] using
        (hasDerivAt_algebraMap (ha i.castSucc j.castSucc)).fun_sub hp

private theorem harrisBallCoordinates_at_inverse {a : A} (ha : star a * J * a = J)
    (z : D) : harrisBallCoordinates (a, harrisBallCoordinates (a⁻¹, z.val)) = z.val := by
  have hd := ballDenom_ne_zero_on_closedBall (inv_preserves ha) z.property
  rw [← harrisBallCoordinates_mul ((mem_harrisBallCoordinateDomain_iff _ _).mpr hd),
    Matrix.mul_nonsing_inv _ (det_ne_zero_of_preserves ha).isUnit, harrisBallCoordinates_one]

private theorem ballDenom_at_inverse {a : A} (ha : star a * J * a = J)
    (z : D) : ballDenom a (harrisBallCoordinates (a⁻¹, z.val)) = (ballDenom a⁻¹ z.val)⁻¹ := by
  have hd := ballDenom_ne_zero_on_closedBall (inv_preserves ha) z.property
  have h := ballDenom_mul (b := a) hd
  rw [Matrix.mul_nonsing_inv _ (det_ne_zero_of_preserves ha).isUnit, ballDenom_one] at h
  apply mul_right_cancel₀ hd
  exact h.symm.trans (inv_mul_cancel₀ hd).symm

theorem hasDerivAt_ballClosedLeviFactorEntry_at_inverse {a : ℝ → A} {X : A}
    (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0)
    (i j : Fin (r + 1)) :
    HasDerivAt (fun t => (ballClosedLeviFactorEntry (hm t) i j).comp
        (ballClosedCoordinates (inv_preserves (hm t)))) (ballLeviTangentEntry X i j) 0 := by
  induction i using Fin.lastCases with
  | last =>
    induction j using Fin.lastCases with
    | last =>
      have h := hasDerivAt_inverse_ballAffineCoordinate_last (a := fun t => (a t)⁻¹)
        (by simp [h0]) hi
      simp only [ballAffineCoordinate_neg, neg_neg] at h
      simp only [ballLeviTangentEntry, Fin.lastCases_last]
      apply h.congr_of_eventuallyEq
      filter_upwards [] with t
      ext z
      simpa only [ContinuousMap.comp_apply, ballClosedLeviFactorEntry_apply, ballLeviFactor,
        ballLevi_last_last, inverse_ballAffineCoordinate_last_apply (inv_preserves (hm t)),
        ballClosedCoordinates, ContinuousMap.coe_mk] using
        ballDenom_at_inverse (hm t) z
    | cast j =>
      simpa [ballClosedLeviFactorEntry, ballLeviTangentEntry] using hasDerivAt_const 0 (0 : Q)
  | cast i =>
    induction j using Fin.lastCases with
    | last =>
      simpa [ballClosedLeviFactorEntry, ballLeviTangentEntry] using hasDerivAt_const 0 (0 : Q)
    | cast j =>
      have h := (hasDerivAt_algebraMap (r := r) (ha i.castSucc j.castSucc)).fun_sub
        ((hasDerivAt_algebraMap (r := r) (ha (last r) j.castSucc)).const_mul (ballCoordinate i))
      simp only [ballLeviTangentEntry, Fin.lastCases_castSucc]
      apply h.congr_of_eventuallyEq
      filter_upwards [] with t
      ext z
      simp [ballClosedLeviFactorEntry_apply, ballLeviFactor, ballFactor, ballClosedCoordinates,
        ballCoordinate, harrisBallCoordinates_at_inverse (hm t) z]

end Langlands.Shimura
