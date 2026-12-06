import Langlands.Shimura.Unitary.HarrisBallDualLevi
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Analysis.Normed.Group.Bounded

/-! # The uniform weight bound for the dual ball model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

open Matrix Langlands.Representation.GLHighestWeight
open scoped NNReal

variable {r : ℕ} (e : Fin r → ℕ)

local notation "M" => Matrix (Fin r) (Fin r) ℂ
local notation "dim" => hwDim (fun _ : Unit => e)
local notation "N" => Matrix (Fin dim) (Fin dim) ℂ

/-- The matrix of a polynomial highest-weight action of a single factor depends continuously
on the input matrix. -/
theorem continuous_hwEval_single : Continuous (fun g : M => hwEval (fun _ : Unit => e) (fun _ => g)) := by
  apply continuous_matrix
  intro i j
  change Continuous (fun g : M => MvPolynomial.aeval (fun v : Var Unit r => g v.2.1 v.2.2)
    (hwMatrix (fun _ : Unit => e) i j))
  simp_rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq_eval_map]
  exact (MvPolynomial.continuous_eval _).comp
    (continuous_pi fun v : Var Unit r => (continuous_apply v.2.2).comp (continuous_apply v.2.1))

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

private theorem ballDensity_eq_inv_height_pow {x : Fin r → ℂ} (hx : harrisBallNormSq x < 1) :
    ballDensity x = ((ballHeight x ^ (r + 1))⁻¹) ^ 2 := by
  rw [ballDensity, ← ballHeight_sq hx, ← inv_pow, ← pow_mul, Nat.mul_comm 2, pow_mul, inv_pow]

/-- If the negative character exceeds the determinant exponent by at least the rank plus one,
the squared norm of the dual section weight times the invariant density is uniformly bounded.
The bound holds after any fixed continuous linear map out of the matrix model. -/
theorem exists_ballLeviDualHighestWeight_bound (s k : ℤ) (hsk : (r : ℤ) + 1 ≤ k - s)
    (J : N →L[ℂ] F) :
    ∃ b : ℝ≥0, ∀ x ∈ harrisNegativeBallSet r,
      ballDensity x * ‖J ((ballLeviDualHighestWeightPolynomials e s k).map
        (MvPolynomial.eval (ballLeviEntries (ballLeviTrivialization x))))‖ ^ 2 ≤ b := by
  let B (x : Fin r → ℂ) := J ((hwEval (fun _ : Unit => e) (fun _ => ballTrivializationInverseBlock x))ᵀ)
  have hB : Continuous B := J.continuous.comp
    ((continuous_hwEval_single e).comp continuous_ballTrivializationInverseBlock).matrix_transpose
  obtain ⟨C, hC⟩ := isCompact_harrisClosedBallSet.exists_bound_of_continuousOn hB.continuousOn
  let b := max C 0
  let m := (k - s - ((r : ℤ) + 1)).toNat
  have hm : k - s = ((r + 1 + m : ℕ) : ℤ) := by dsimp [m]; omega
  refine ⟨⟨b ^ 2, sq_nonneg b⟩, fun x hx => ?_⟩
  have hx' := (mem_harrisNegativeBallSet_iff x).mp hx
  have hh := ballHeight_pos hx'
  have hhle : ballHeight x ≤ 1 := by
    have hsq := ballHeight_sq hx'
    have hnn : 0 ≤ harrisBallNormSq x := Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _
    nlinarith
  obtain ⟨g, z, hg⟩ := exists_ballLevi_of_mem_complexLeviSet
    (ballLeviTrivialization_mem_complexLeviSet hx)
  have hnorm : ‖((-1 : ℂ) ^ k) * (ballHeight x : ℂ) ^ (k - s)‖ =
      ballHeight x ^ (r + 1) * ballHeight x ^ m := by
    rw [hm, _root_.zpow_natCast, norm_mul, norm_zpow, norm_neg, norm_one, _root_.one_zpow, one_mul,
      norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hh.le, pow_add]
  have hpow : ballHeight x ^ (r + 1) ≠ 0 := pow_ne_zero _ hh.ne'
  have hcancel : (ballHeight x ^ (r + 1))⁻¹ * (ballHeight x ^ (r + 1) * ballHeight x ^ m * ‖B x‖) =
      ballHeight x ^ m * ‖B x‖ := by
    rw [mul_assoc (ballHeight x ^ (r + 1)), ← mul_assoc, inv_mul_cancel₀ hpow, one_mul]
  have hle : ballHeight x ^ m * ‖B x‖ ≤ b := by
    calc
      ballHeight x ^ m * ‖B x‖ ≤ ‖B x‖ := mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hh.le hhle)
      _ ≤ C := hC x (harrisNegativeBallSet_subset_closedBall hx)
      _ ≤ b := le_max_left _ _
  rw [hg, eval_ballLeviDualHighestWeightPolynomials, ballLeviDualHighestWeightMatrix_trivialization e s k g z x hx' hg.symm,
    map_smul, norm_smul, hnorm, ballDensity_eq_inv_height_pow hx', ← mul_pow]
  change ((ballHeight x ^ (r + 1))⁻¹ * (ballHeight x ^ (r + 1) * ballHeight x ^ m * ‖B x‖)) ^ 2 ≤ b ^ 2
  rw [hcancel]
  exact pow_le_pow_left₀ (by positivity) hle _

end Langlands.Shimura
