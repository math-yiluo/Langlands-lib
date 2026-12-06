import Langlands.Shimura.Unitary.HarrisBallLieAction
import Langlands.Shimura.Unitary.HarrisBallOriginEvaluation

/-! # The polynomial Lie action evaluated at the origin -/

noncomputable section

open Matrix MeasureTheory MvPolynomial

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "P" => MvPolynomial (Fin r) ℂ
local notation "R" => MvPolynomial (BallLeviVariable r) ℂ
local notation "last" => Fin.last r

/-- The derivative of the Levi factor at the origin keeps the two diagonal blocks. -/
def ballLeviTangentAtOrigin (X : A) : A :=
  ballLevi (X.submatrix Fin.castSucc Fin.castSucc) (X last last)

private theorem eval_ballAffinePolynomial_zero (X : A) (i : Fin (r + 1)) :
    eval 0 (∑ j : Fin (r + 1), C (X i j) *
      Fin.lastCases 1 (fun k : Fin r => MvPolynomial.X k) j : P) = X i last := by
  rw [Fin.sum_univ_castSucc]
  simp

private theorem eval_ballPullbackTangent_zero (X : A) (p : P) :
    eval 0 (ballPullbackTangent X p) =
      ∑ i : Fin r, eval 0 (pderiv i p) * X i.castSucc last := by
  simp only [ballPullbackTangent, map_sum, map_mul, ballCoordinateTangentPolynomial,
    map_sub, eval_X, Pi.zero_apply, zero_mul, sub_zero]
  exact Finset.sum_congr rfl fun i _ =>
    congrArg (eval 0 (pderiv i p) * ·) (eval_ballAffinePolynomial_zero X i.castSucc)

private theorem eval_ballLeviTangentPolynomialEntry_zero (X : A) (i j : Fin (r + 1)) :
    eval 0 (ballLeviTangentPolynomialEntry X i j) = ballLeviTangentAtOrigin X i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [ballLeviTangentPolynomialEntry, ballLeviTangentAtOrigin,
      Fin.lastCases_last, Fin.lastCases_castSucc, ballLevi_last_last, ballLevi_castSucc_last,
      ballLevi_last_castSucc, ballLevi_castSucc_castSucc, Matrix.submatrix_apply,
      map_zero, map_sub, map_mul, eval_C, eval_X, Pi.zero_apply, zero_mul, sub_zero]
  exact eval_ballAffinePolynomial_zero X last

private def originEntryTangent (X : A) : BallLeviVariable r → ℂ :=
  Sum.elim (fun ij => ballLeviTangentAtOrigin X ij.1 ij.2)
    (fun ij => ballLeviTangentAtOrigin (-X) ij.1 ij.2)

private theorem eval_ballLeviEvaluationTangent_zero (X : A) (q : R) :
    eval 0 (ballLeviEvaluationTangent X q) =
      ∑ i, eval (ballLeviEntries (1 : A)) (pderiv i q) * originEntryTangent X i := by
  simp only [ballLeviEvaluationTangent, map_sum, map_mul, eval_C]
  apply Finset.sum_congr rfl
  intro i _
  cases i with
  | inl ij =>
    exact congrArg (_ * ·) (eval_ballLeviTangentPolynomialEntry_zero X ij.1 ij.2)
  | inr ij =>
    exact congrArg (_ * ·) (eval_ballLeviTangentPolynomialEntry_zero (-X) ij.1 ij.2)

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [Nontrivial F]
variable (τ : BallLeviAction r F) (W : BallSectionWeight r F) (hτ : τ.IsRegular)
variable (hW : ∀ z, W.toFun z = τ.toFun (ballLeviTrivialization z))
variable (hirr : τ.IsIrreducibleOnStabilizer)

local notation "L²" => Lp F 2 (ballMeasure r)
local notation "E" => ballPolynomialDomain W
local notation "ev₀" => ballEvaluateOrigin W τ hW

include hirr in
private theorem evalOrigin_polynomial (p : P) (v : F) :
    ev₀ (ballPolynomialToLp W p v) = eval 0 p • v := by
  rw [ballEvaluateOrigin_polynomial W τ hW hirr]
  change ContinuousMap.evalAlgHom ℂ ℂ (ballClosedOrigin r) (aeval ballCoordinate p) • v = _
  rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {d : I}

local notation "D" => ballPolynomialLieAction W τ hτ hW (d := d)

include hirr in
/-- At the origin, the Lie action of `Y` is the sum of the translation derivative and
the fiber derivative along the diagonal Levi blocks of `Y`. The latter can be computed
using any complex Levi curve with those first-order blocks and their negatives
in its inverse. -/
theorem ballEvaluateOrigin_ballPolynomialLieAction
    (Y : HarrisUnitaryLieAlgebra (r + 1) I) (p : P) (v b : F)
    {a : ℝ → A} (ha : ∀ t, a t ∈ ballComplexLeviSet r) (h0 : a 0 = 1)
    (hforward : ∀ i j, HasDerivAt (fun t => a t i j)
      (ballLeviTangentAtOrigin (Y.matrices d) i j) 0)
    (hinverse : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j)
      (ballLeviTangentAtOrigin (-Y.matrices d) i j) 0)
    (hb : HasDerivAt (fun t => τ.toFun (a t) v) b 0) :
    ev₀ (D Y (ballPolynomialGenerator W p v) : L²) =
      (∑ i : Fin r, eval 0 (pderiv i p) * (-Y.matrices d) i.castSucc last) • v +
        eval 0 p • b := by
  have hdata := hτ
  obtain ⟨n, q, T, hT⟩ := hdata
  let x := Y.matrices d
  have hderiv (q : R) : HasDerivAt (fun t => eval (ballLeviEntries (a t)) q)
      (eval 0 (ballLeviEvaluationTangent x q)) 0 := by
    have h (i : BallLeviVariable r) :
        HasDerivAt (fun t => ballLeviEntries (a t) i) (originEntryTangent x i) 0 := by
      cases i with
      | inl ij => exact hforward ij.1 ij.2
      | inr ij => exact hinverse ij.1 ij.2
    simpa only [eval_ballLeviEvaluationTangent_zero, aeval_eq_eval, h0] using
      (Langlands.hasDerivAt_mvPolynomial_aeval h q)
  have hb' : HasDerivAt (fun t => τ.toFun (a t) v)
      (∑ i, eval 0 (ballLeviEvaluationTangent x (q i)) • T i v) 0 := by
    have hfun (t : ℝ) : τ.toFun (a t) v = ∑ i, eval (ballLeviEntries (a t)) (q i) • T i v := by
      rw [hT _ (ha t)]
      simp
    simp_rw [hfun]
    exact HasDerivAt.fun_sum fun i _ => (hderiv (q i)).smul_const (T i v)
  have hbd := hb'.unique hb
  change ev₀ (ballPolynomialComplexDerivative W τ hτ hW (d := d) Y
    (ballPolynomialGenerator W p v) : L²) = _
  rw [ballPolynomialComplexDerivative_apply_polynomial W τ hτ hW Y q T hT,
    ballWeightedPolynomialTangent]
  simp only [map_add, map_sum, evalOrigin_polynomial τ W hW hirr,
    eval_ballPullbackTangent_zero, map_mul, mul_smul]
  congr 1
  calc
    _ = ∑ i, eval 0 p • (eval 0 (ballLeviEvaluationTangent x (q i)) • T i v) :=
      Finset.sum_congr rfl fun _ _ => smul_comm _ _ _
    _ = _ := by rw [← Finset.smul_sum, hbd]

end Langlands.Shimura
