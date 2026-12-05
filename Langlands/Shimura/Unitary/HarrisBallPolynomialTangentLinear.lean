import Langlands.Shimura.Unitary.HarrisBallWeightedDerivative

/-! # Matrix linearity of the polynomial tangent formulas -/

noncomputable section

open Matrix MeasureTheory MvPolynomial

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ} {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "P" => MvPolynomial (Fin r) ℂ
local notation "L²" => Lp F 2 (ballMeasure r)

private def polynomialEntry (i j : Fin (r + 1)) : A →ₗ[ℂ] P :=
  (Algebra.linearMap ℂ P).comp (Matrix.entryLinearMap ℂ ℂ i j)

private def affineLinear (i : Fin (r + 1)) : A →ₗ[ℂ] P :=
  ∑ j : Fin (r + 1),
    (LinearMap.mulRight ℂ (Fin.lastCases 1 (fun k : Fin r => X k) j)).comp (polynomialEntry i j)

private def coordinateLinear (i : Fin r) : A →ₗ[ℂ] P :=
  affineLinear i.castSucc - (LinearMap.mulLeft ℂ (X i)).comp (affineLinear (Fin.last r))

private theorem coordinateLinear_apply (i : Fin r) (Y : A) :
    coordinateLinear i Y = ballCoordinateTangentPolynomial Y i := by
  simp only [coordinateLinear, affineLinear, polynomialEntry, LinearMap.sub_apply,
    LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.sum_apply, LinearMap.mulRight_apply]
  rfl

private def leviEntryLinear (i j : Fin (r + 1)) : A →ₗ[ℂ] P :=
  Fin.lastCases (Fin.lastCases (affineLinear (Fin.last r)) (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' => polynomialEntry i'.castSucc j'.castSucc -
      (LinearMap.mulLeft ℂ (X i')).comp (polynomialEntry (Fin.last r) j'.castSucc)) j) i

private theorem leviEntryLinear_apply (i j : Fin (r + 1)) (Y : A) :
    leviEntryLinear i j Y = ballLeviTangentPolynomialEntry Y i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp only [leviEntryLinear, ballLeviTangentPolynomialEntry, Fin.lastCases_last,
      Fin.lastCases_castSucc, LinearMap.zero_apply, LinearMap.sub_apply, LinearMap.comp_apply,
      LinearMap.mulLeft_apply, affineLinear, polynomialEntry, LinearMap.sum_apply,
      LinearMap.mulRight_apply] <;> rfl

private def pullbackLinear (p : P) : A →ₗ[ℂ] P :=
  ∑ i, (LinearMap.mulLeft ℂ (pderiv i p)).comp (coordinateLinear i)

private theorem pullbackLinear_apply (p : P) (Y : A) :
    pullbackLinear p Y = ballPullbackTangent Y p := by
  simp only [pullbackLinear, ballPullbackTangent, LinearMap.sum_apply, LinearMap.comp_apply,
    LinearMap.mulLeft_apply, coordinateLinear_apply]

private def leviEntryOrInverseLinear : BallLeviVariable r → A →ₗ[ℂ] P :=
  Sum.elim (fun ij => leviEntryLinear ij.1 ij.2) (fun ij => -leviEntryLinear ij.1 ij.2)

private def leviEvaluationLinear (q : MvPolynomial (BallLeviVariable r) ℂ) : A →ₗ[ℂ] P :=
  ∑ i, (LinearMap.mulLeft ℂ (C (eval (ballLeviEntries (1 : A)) (pderiv i q)))).comp
    (leviEntryOrInverseLinear i)

private theorem leviEvaluationLinear_apply (q : MvPolynomial (BallLeviVariable r) ℂ) (Y : A) :
    leviEvaluationLinear q Y = ballLeviEvaluationTangent Y q := by
  unfold leviEvaluationLinear ballLeviEvaluationTangent
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.mulLeft_apply]
  apply Finset.sum_congr rfl
  intro i _
  congr 1
  change leviEntryOrInverseLinear i Y =
    Sum.elim (fun ij : Fin (r + 1) × Fin (r + 1) => ballLeviTangentPolynomialEntry Y ij.1 ij.2)
      (fun ij => ballLeviTangentPolynomialEntry (-Y) ij.1 ij.2) i
  cases i with
  | inl ij => exact leviEntryLinear_apply ij.1 ij.2 Y
  | inr ij =>
    change -(leviEntryLinear ij.1 ij.2 Y) = _
    rw [← map_neg]
    exact leviEntryLinear_apply ij.1 ij.2 (-Y)

/-- The tangent on one weighted polynomial vector as a complex-linear function of the matrix. -/
def ballWeightedPolynomialTangentLinear (W : BallSectionWeight r F) {n : ℕ}
    (q : Fin n → MvPolynomial (BallLeviVariable r) ℂ) (T : Fin n → F →L[ℂ] F)
    (p : P) (v : F) : A →ₗ[ℂ] L² :=
  ((LinearMap.applyₗ (R := ℂ) v).comp (ballPolynomialToLp W)).comp (-pullbackLinear p) +
    ∑ i, ((LinearMap.applyₗ (R := ℂ) (T i v)).comp (ballPolynomialToLp W)).comp
      ((LinearMap.mulRight ℂ p).comp (leviEvaluationLinear (q i)))

theorem ballWeightedPolynomialTangentLinear_apply (W : BallSectionWeight r F) {n : ℕ}
    (q : Fin n → MvPolynomial (BallLeviVariable r) ℂ) (T : Fin n → F →L[ℂ] F)
    (p : P) (v : F) (Y : A) :
    ballWeightedPolynomialTangentLinear W q T p v Y = ballWeightedPolynomialTangent W q T Y p v := by
  simp only [ballWeightedPolynomialTangentLinear, ballWeightedPolynomialTangent, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.sum_apply, LinearMap.mulRight_apply,
    leviEvaluationLinear_apply, LinearMap.neg_apply]
  rw [← map_neg, pullbackLinear_apply]
  rfl

end Langlands.Shimura
