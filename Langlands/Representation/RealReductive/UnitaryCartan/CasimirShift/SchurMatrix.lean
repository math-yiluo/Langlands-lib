import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.SchurRadial
import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TracePolynomialCalculus

/-! # The trace Casimir on matrix Jacobi–Trudi functions -/

noncomputable section

open Finset MvPolynomial Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ} (p : ι → ℕ)

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "L" => unitaryLie ι n p

private theorem derivativePair_tracePower (i j : ι) (k l : ℕ) (M : A) :
    derivativePair p (tracePower i k) (tracePower j l) M =
      if i = j then (k : ℂ) * l * tracePower i (k + l) M else 0 := by
  rw [derivativePair, sum_tracePower_deriv_mul]
  by_cases h : i = j
  · subst j
    rw [tracePowerSymbol, ite_eq_left rfl, ite_eq_left rfl]
    rw [show powerTrace (k + l) (characteristicCoordinates M i) = tracePower i (k + l) M from
      powerTrace_charpoly (k + l) (M i)]
  · simp [tracePowerSymbol, h]

omit [Fintype ι] [DecidableEq ι] in
/-- The Jacobi–Trudi function of one factor of the ambient matrix product. -/
def factorJacobiTrudi (i : ι) (α : Fin n → ℤ) (M : A) : ℂ :=
  matrixJacobiTrudi α (M i)

omit [DecidableEq ι] in
/-- The Jacobi–Trudi function of one matrix factor is smooth on the ambient product. -/
theorem contDiff_matrixJacobiTrudi (i : ι) (α : Fin n → ℤ) :
    ContDiff ℝ ∞ (factorJacobiTrudi i α) := by
  obtain ⟨Q, _, hQ⟩ := exists_jacobiTrudi_powerSum α
  have hF : factorJacobiTrudi i α =
      fun N => eval (fun a : Fin n => tracePower i (a.val + 1) N) Q := funext fun N => hQ (N i)
  rw [hF]
  exact contDiff_eval_smooth (fun a : Fin n => tracePower i (a.val + 1))
    (fun a => contDiff_tracePower i (a.val + 1)) Q

set_option maxHeartbeats 800000 in
/-- The trace Casimir acts on the Jacobi–Trudi function by its quadratic eigenvalue. -/
theorem operator_matrixJacobiTrudi (i : ι) (α : Fin n → ℤ) (hα : ∀ a, 0 ≤ α a) (M : A) :
    operator p (factorJacobiTrudi i α) M = (weightCasimir α : ℂ) * factorJacobiTrudi i α M := by
  obtain ⟨Q, hQ, hMQ⟩ := exists_jacobiTrudi_powerSum α
  obtain ⟨z, _, hz⟩ := exists_characteristicRoots (M i)
  let P (k : ℕ) := tracePower i k M
  have hP : P = fun k => ∑ j, z j ^ k := funext hz
  have hx : (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) = fun a => P (a.val + 1) :=
    funext fun a => (hz (a.val + 1)).symm
  have h := powerSumRadial_jacobiTrudi α hα Q hQ z
  rw [hx, ← hP, aeval_eq_eval] at h
  have hF : factorJacobiTrudi i α =
      fun N => eval (fun a : Fin n => tracePower i (a.val + 1) N) Q := funext fun N => hMQ (N i)
  rw [hF, operator_eval_smooth p _ (fun a => contDiff_tracePower i (a.val + 1)) Q M]
  simpa only [powerSumRadial, P, aeval_eq_eval, operator_tracePower, derivativePair_tracePower,
    ite_eq_left rfl, ite_true] using h

set_option maxHeartbeats 800000 in
/-- Pairing the Jacobi–Trudi function with a logarithmic determinant derivative
gives the sum of its weights in that factor. -/
theorem derivativePair_matrixJacobiTrudi_of_trace (i j : ι) (α : Fin n → ℤ)
    (hα : ∀ a, 0 ≤ α a) {H : A → ℂ} (hH : ContDiff ℝ ∞ H) (c : ℂ) (M : A)
    (hD : ∀ X : L, leftInvariantDeriv (X : A) H M = c * traceDirection j 1 (X : A) * H M) :
    derivativePair p (factorJacobiTrudi i α) H M =
      if i = j then c * (∑ a, (α a : ℂ)) * (factorJacobiTrudi i α M * H M) else 0 := by
  obtain ⟨Q, hQ, hMQ⟩ := exists_jacobiTrudi_powerSum α
  have hpair (k : ℕ) : derivativePair p (tracePower i k) H M =
      if i = j then c * H M * ((k : ℂ) * tracePower i k M) else 0 := by
    rw [derivativePair]
    simp only [leftInvariantDeriv_tracePower, hD]
    have hterm (X : A) :
        (k : ℂ) * traceDirection i (M i ^ k) X * (c * traceDirection j 1 X * H M) =
          (c * H M * (k : ℂ)) * (traceDirection i (M i ^ k) X * traceDirection j 1 X) := by ring
    simp_rw [hterm, ← mul_smul_comm (x := c * H M * (k : ℂ)), ← mul_sum]
    rw [sum_traceDirection_mul]
    by_cases hij : i = j
    · subst j
      simp [tracePower, mul_assoc]
    · simp [hij]
  have hF : factorJacobiTrudi i α =
      fun N => eval (fun a : Fin n => tracePower i (a.val + 1) N) Q := funext fun N => hMQ (N i)
  rw [hF, derivativePair_eval_smooth p _ (fun a => contDiff_tracePower i (a.val + 1)) Q hH M]
  simp_rw [hpair]
  by_cases hij : i = j
  · simp only [ite_eq_left hij]
    obtain ⟨z, _, hz⟩ := exists_characteristicRoots (M i)
    let P (k : ℕ) := tracePower i k M
    have hP : P = fun k => ∑ j, z j ^ k := funext hz
    have hx : (fun a : Fin n => ∑ j, z j ^ (a.val + 1)) = fun a => P (a.val + 1) :=
      funext fun a => (hz (a.val + 1)).symm
    have h := powerSumEuler_jacobiTrudi α hα Q hQ z
    rw [hx, ← hP, aeval_eq_eval] at h
    calc
      _ = c * H M * powerSumEuler P Q := by
        simp only [powerSumEuler, P, aeval_eq_eval, mul_sum]
        exact sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [h]; dsimp only [P]; ring
  · simp [hij]

end Langlands.RealReductive.UnitaryCasimir
