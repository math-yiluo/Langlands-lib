import Langlands.Representation.RealReductive.UnitaryCartan.CasimirShift.TracePower
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # Invariant derivatives of the determinant -/

noncomputable section

open Langlands.LinearLieGroup Langlands.Shimura
open scoped ContDiff Matrix

namespace Langlands.RealReductive.UnitaryCasimir

variable {ι : Type*} [Fintype ι] {n : ℕ}

attribute [local instance] productMatricesNormedRing productMatricesNormedAlgebra

local notation "A" => ProductMatrices ι n
local notation "Mₙ" => Matrix (Fin n) (Fin n) ℂ

private theorem hasDerivAt_det_one_add_smul (Z : Mₙ) :
    HasDerivAt (fun t : ℝ => (1 + t • Z).det) Z.trace 0 := by
  let P : Polynomial ℂ := (1 + (Polynomial.X : Polynomial ℂ) • Z.map Polynomial.C).det
  have h : HasDerivAt (fun z : ℂ => P.eval z) Z.trace (0 : ℂ) := by
    simpa only [P, Matrix.derivative_det_one_add_X_smul] using P.hasDerivAt (0 : ℂ)
  have hr : HasDerivAt (fun t : ℝ => P.eval (t : ℂ)) Z.trace 0 := by
    apply HasDerivAt.comp_ofReal (e := fun z => P.eval z)
    rw [Complex.ofReal_zero]
    exact h
  have he (t : ℝ) : P.eval (t : ℂ) = (1 + t • Z).det := by
    change (Polynomial.evalRingHom (t : ℂ)) P = _
    unfold P
    rw [RingHom.map_det]
    congr 1
    ext a b
    change (Polynomial.evalRingHom (t : ℂ))
      ((1 : Matrix (Fin n) (Fin n) (Polynomial ℂ)) a b + Polynomial.X * Polynomial.C (Z a b)) =
      (1 : Mₙ) a b + t • Z a b
    by_cases hab : a = b <;> simp [Matrix.one_apply, hab, Complex.real_smul] <;> exact mul_comm _ _
  simpa only [he] using hr

private theorem contDiff_factorDeterminant (i : ι) :
    ContDiff ℝ ∞ (fun M : A => (M i).det) := by
  have he (a b : Fin n) : ContDiff ℝ ∞ (fun M : A => M i a b) := by
    let l : A →ₗ[ℝ] ℂ :=
      { toFun := fun M => M i a b
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact l.toContinuousLinearMap.contDiff
  simp only [Matrix.det_apply']
  exact ContDiff.sum fun σ _ => contDiff_const.mul (contDiff_prod fun b _ => he (σ b) b)

private theorem leftInvariantDeriv_factorDeterminant (i : ι) (X M : A) :
    leftInvariantDeriv X (fun N : A => (N i).det) M =
      traceDirection i 1 X * (M i).det := by
  have hline : HasDerivAt (fun t : ℝ => M + t • (M * X)) (M * X) 0 := by
    simpa only [one_smul] using ((hasDerivAt_id' (x := (0 : ℝ))).smul_const (M * X)).const_add M
  have hF := ((contDiff_factorDeterminant i).differentiable (by simp) M).hasFDerivAt
  have hcomp := hF.comp_hasDerivAt_of_eq 0 hline (by simp)
  have he (t : ℝ) : ((M + t • (M * X)) i).det = (M i).det * (1 + t • X i).det := by
    change (M i + t • (M i * X i)).det = _
    rw [← Matrix.det_mul, mul_add, mul_one, mul_smul_comm]
  have hdet := (hasDerivAt_det_one_add_smul (X i)).const_mul (M i).det
  simp only [Function.comp_def, he] at hcomp
  rw [leftInvariantDeriv, hcomp.unique hdet, traceDirection_apply, one_mul, mul_comm]

/-- Integer determinant powers on the unitary group extended smoothly to all matrices. -/
def determinantTwist (i : ι) (m : ℤ) (M : A) : ℂ :=
  match m with
  | Int.ofNat k => (M i).det ^ k
  | Int.negSucc k => starRingEnd ℂ (M i).det ^ (k + 1)

/-- Invariant differentiation over the reals commutes with complex conjugation. -/
theorem leftInvariantDeriv_conj (X M : A) {F : A → ℂ} (hF : DifferentiableAt ℝ F M) :
    leftInvariantDeriv X (fun N => starRingEnd ℂ (F N)) M =
      starRingEnd ℂ (leftInvariantDeriv X F M) := by
  let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
  change fderiv ℝ (c ∘ F) M (M * X) = c (fderiv ℝ F M (M * X))
  rw [(c.hasFDerivAt.comp M hF.hasFDerivAt).fderiv]
  rfl

theorem contDiff_determinantTwist (i : ι) (m : ℤ) :
    ContDiff ℝ ∞ (determinantTwist (n := n) i m) := by
  cases m with
  | ofNat k => exact (contDiff_factorDeterminant i).pow k
  | negSucc k =>
      let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
      exact (c.contDiff.comp (contDiff_factorDeterminant i)).pow (k + 1)

variable [DecidableEq ι] (p : ι → ℕ)

local notation "G" => productUnitaryGroup ι n p
local notation "val" => unitaryMatrices ι n p
local notation "σ" => productUnitaryInvolution ι n p

omit [Fintype ι] [DecidableEq ι] in
private theorem det_adjoint (i : ι) (M : A) :
    (σ M i).det = starRingEnd ℂ (M i).det := by
  change (signatureAdjoint n (p i) (M i)).det = _
  let J := signatureUnit n (p i)
  change ((↑J⁻¹ : Mₙ) * (M i)ᴴ * (J : Mₙ)).det = _
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_conjTranspose, mul_right_comm,
    ← Matrix.det_mul, Units.inv_mul, Matrix.det_one, one_mul]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem determinantTwist_unitaryMatrices (i : ι) (m : ℤ) (g : G) :
    determinantTwist i m (val g) = (val g i).det ^ m := by
  cases m with
  | ofNat k => simp [determinantTwist]
  | negSucc k =>
      have h := (σ).mem_unitary_iff (g : Aˣ) |>.mp g.property
      have hi := congrArg (fun M : A => (M i).det) h
      change (val g i * σ (val g) i).det = (1 : Mₙ).det at hi
      rw [Matrix.det_mul, det_adjoint p, Matrix.det_one] at hi
      simp only [determinantTwist, zpow_negSucc, eq_inv_of_mul_eq_one_right hi, inv_pow]

omit [DecidableEq ι] in
private theorem leftInvariantDeriv_pow_of_scalar (X M : A) {F : A → ℂ}
    (hF : DifferentiableAt ℝ F M) (c : ℂ)
    (h : leftInvariantDeriv X F M = c * F M) (k : ℕ) :
    leftInvariantDeriv X (fun N => F N ^ k) M = (k : ℂ) * c * F M ^ k := by
  cases k with
  | zero => simp [leftInvariantDeriv]
  | succ k =>
      rw [leftInvariantDeriv, fderiv_fun_pow _ hF, smul_apply,
        ← leftInvariantDeriv, h, nsmul_eq_mul, smul_eq_mul,
        Nat.succ_sub_one, pow_succ]
      ring

omit [DecidableEq ι] in
theorem leftInvariantDeriv_determinantTwist (i : ι) (m : ℤ) (X : unitaryLie ι n p) (M : A) :
    leftInvariantDeriv (X : A) (determinantTwist i m) M =
      (m : ℂ) * traceDirection i 1 (X : A) * determinantTwist i m M := by
  have hF := (contDiff_factorDeterminant i).differentiable (by simp) M
  cases m with
  | ofNat k =>
      change leftInvariantDeriv (X : A) (fun N => (N i).det ^ k) M =
        ((k : ℤ) : ℂ) * traceDirection i 1 (X : A) * (M i).det ^ k
      rw [Int.cast_natCast]
      exact leftInvariantDeriv_pow_of_scalar (X : A) M hF (traceDirection i 1 (X : A))
        (leftInvariantDeriv_factorDeterminant i (X : A) M) k
  | negSucc k =>
      let F : A → ℂ := fun N => starRingEnd ℂ (N i).det
      let c : ℂ →L[ℝ] ℂ := Complex.conjCLE
      have hFc : DifferentiableAt ℝ F M := c.differentiableAt.comp M hF
      have htr : starRingEnd ℂ (traceDirection i 1 (X : A)) =
          -traceDirection i 1 (X : A) := by
        simpa only [pow_zero] using conj_traceDirection p i (1 : G) X 0
      have hD : leftInvariantDeriv (X : A) F M = -traceDirection i 1 (X : A) * F M := by
        change leftInvariantDeriv (X : A) (fun N => starRingEnd ℂ (N i).det) M = _
        rw [leftInvariantDeriv_conj _ _ hF, leftInvariantDeriv_factorDeterminant, map_mul, htr]
      change leftInvariantDeriv (X : A) (fun N => F N ^ (k + 1)) M =
        (Int.negSucc k : ℂ) * traceDirection i 1 (X : A) * F M ^ (k + 1)
      simpa only [Int.cast_negSucc, Int.cast_natCast, neg_mul, mul_neg]
        using leftInvariantDeriv_pow_of_scalar (X : A) M hFc
          (-traceDirection i 1 (X : A)) hD (k + 1)

theorem operator_determinantTwist (i : ι) (m : ℤ) (M : A) :
    operator p (determinantTwist i m) M =
      ((n : ℂ) * (m : ℂ) ^ 2) * determinantTwist i m M := by
  have hF := (contDiff_determinantTwist i m).differentiable (by simp) M
  have hDD (X : unitaryLie ι n p) :
      leftInvariantDeriv (X : A) (leftInvariantDeriv (X : A) (determinantTwist i m)) M =
        (traceDirection i 1 (X : A) * traceDirection i 1 (X : A)) *
          ((m : ℂ) ^ 2 * determinantTwist i m M) := by
    rw [show leftInvariantDeriv (X : A) (determinantTwist i m) =
        fun N => (m : ℂ) * traceDirection i 1 (X : A) * determinantTwist i m N from
      funext (leftInvariantDeriv_determinantTwist p i m X)]
    rw [leftInvariantDeriv, fderiv_const_mul hF, smul_apply,
      smul_eq_mul, ← leftInvariantDeriv, leftInvariantDeriv_determinantTwist p]
    ring
  calc
    _ = (∑ d : (ι × Fin n × Fin n) × Bool,
        squareWeight p d.1 • (traceDirection i 1 (direction p d.1 d.2 : A) *
          traceDirection i 1 (direction p d.1 d.2 : A))) *
        ((m : ℂ) ^ 2 * determinantTwist i m M) := by
      rw [operator, Finset.sum_mul]
      exact Finset.sum_congr rfl fun d _ => by rw [hDD, smul_mul_assoc]
    _ = _ := by rw [sum_traceDirection_mul p]; simp [mul_assoc]

end Langlands.RealReductive.UnitaryCasimir
