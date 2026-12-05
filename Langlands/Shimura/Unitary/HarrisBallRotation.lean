import Langlands.Shimura.Unitary.HarrisBallHomogeneous
import Langlands.Shimura.Unitary.HarrisBallPolynomialAction

/-!
# Compact phase rotations on weighted ball polynomials

A phase in the last diagonal entry rotates the ball by its inverse. In the
induced action the pullback therefore contributes the phase raised to the
total polynomial degree.
-/

open Matrix MeasureTheory

set_option autoImplicit false

namespace Langlands.Shimura

variable {r : ℕ}

local notation "V" => (Fin r → ℂ)
local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "J" => signatureMatrix (r + 1) r
local notation "B" => harrisNegativeBallSet r
local notation "D" => HarrisClosedBall r

/-- The diagonal matrix with first block the identity and last entry `u`. -/
def ballPhaseMatrix (r : ℕ) (u : ℂ) : Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ :=
  diagonal (Fin.lastCases u (fun _ => 1))

theorem ballPhaseMatrix_eq_ballLevi (u : ℂ) :
    ballPhaseMatrix r u = ballLevi 1 u := by
  ext i j
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j <;>
    simp [ballPhaseMatrix, Matrix.diagonal_apply, Matrix.one_apply,
      Fin.castSucc_ne_last, (Fin.castSucc_ne_last _).symm]

theorem ballPhaseMatrix_preserves {u : ℂ} (hu : ‖u‖ = 1) :
    star (ballPhaseMatrix r u) * J * ballPhaseMatrix r u = J := by
  have hnorm : star u * u = 1 := by
    simpa [hu] using Complex.conj_mul' u
  rw [ballPhaseMatrix, Matrix.star_eq_conjTranspose, diagonal_conjTranspose, signatureMatrix,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  apply congrArg Matrix.diagonal
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Pi.star_apply, Fin.lastCases_last, Fin.val_last, lt_irrefl, ite_false,
      mul_right_comm (star u), hnorm, one_mul]
  · simp [Pi.star_apply]

theorem ballPhaseMatrix_inv {u : ℂ} (hu : u ≠ 0) :
    (ballPhaseMatrix r u)⁻¹ = ballPhaseMatrix r u⁻¹ := by
  apply Matrix.inv_eq_left_inv
  rw [ballPhaseMatrix_eq_ballLevi, ballPhaseMatrix_eq_ballLevi, ballLevi_mul, one_mul,
    inv_mul_cancel₀ hu, ballLevi_one]

theorem ballDenom_ballPhaseMatrix (u : ℂ) (z : V) :
    ballDenom (ballPhaseMatrix r u) z = u := by
  simp [ballDenom_eq, ballPhaseMatrix_eq_ballLevi]

theorem harrisBallCoordinates_ballPhaseMatrix (u : ℂ) (z : V) :
    harrisBallCoordinates (ballPhaseMatrix r u, z) = u⁻¹ • z := by
  funext i
  rw [harrisBallCoordinates_apply, ballDenom_ballPhaseMatrix]
  simp [ballPhaseMatrix, Matrix.mulVec_diagonal, div_eq_mul_inv, mul_comm]

/-- For a unit phase the rotation belongs to the stabilizer of the origin. -/
theorem ballPhaseMatrix_mem_ballStabilizerSet {u : ℂ} (hu : ‖u‖ = 1) :
    ballPhaseMatrix r u ∈ ballStabilizerSet r :=
  ⟨ballPhaseMatrix_preserves hu, by simp [harrisBallCoordinates_ballPhaseMatrix]⟩

theorem ballPhaseMatrix_commute {a : A} (ha : a ∈ ballStabilizerSet r) (u : ℂ) :
    Commute (ballPhaseMatrix r u) a := by
  have h := (ballStabilizerSet_subset_complexLeviSet ha).2
  change ballPhaseMatrix r u * a = a * ballPhaseMatrix r u
  ext i j
  simp only [ballPhaseMatrix, Matrix.diagonal_mul, Matrix.mul_diagonal]
  refine Fin.lastCases ?_ (fun i' => ?_) i <;>
    refine Fin.lastCases ?_ (fun j' => ?_) j
  · simp [mul_comm]
  · simp [(offDiag_eq_zero_of_commute h j').2]
  · simp [(offDiag_eq_zero_of_commute h i').1]
  · simp

theorem ballLeviFactor_ballPhaseMatrix (u : ℂ) (z : V) :
    ballLeviFactor (ballPhaseMatrix r u) z = ballPhaseMatrix r u := by
  rw [ballLeviFactor, ballDenom_ballPhaseMatrix, ballPhaseMatrix_eq_ballLevi]
  congr 1
  ext i j
  simp [ballFactor]

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]

local notation "L²" => Lp F 2 (ballMeasure r)

variable (τ : BallLeviAction r F) (W : BallSectionWeight r F)

/-- A pointwise transformation in Levi coordinates gives the equality of the
corresponding weighted sections in invariant `L²`. -/
theorem ballInducedOperator_ballWeightedToLp
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {a : A} (ha : star a * J * a = J) {f g : C(D, F)}
    (hformula : ∀ (z : D), z.val ∈ B →
      g z = τ.toFun (ballLeviFactor a (ballClosedCoordinates (inv_preserves ha) z).val)
        (f (ballClosedCoordinates (inv_preserves ha) z))) :
    ballInducedOperator τ.stabilizerAction ha (ballWeightedToLp W f) = ballWeightedToLp W g := by
  let hm := measurePreserving_harrisBallCoordinates (inv_preserves ha)
  apply Lp.ext
  filter_upwards [coeFn_ballInducedOperator τ.stabilizerAction ha (ballWeightedToLp W f),
    hm.quasiMeasurePreserving.ae_eq_comp (coeFn_ballWeightedToLp W f),
    coeFn_ballWeightedToLp W g, ae_mem_harrisNegativeBallSet] with z hact hsrc hdst hz
  simp only [Function.comp_apply] at hsrc
  let z' : D := ⟨z, harrisNegativeBallSet_subset_closedBall hz⟩
  let y := ballClosedCoordinates (inv_preserves ha) z'
  have hy : harrisBallCoordinates (a⁻¹, z) ∈ harrisClosedBallSet r := y.2
  rw [hact, hsrc, hdst, ballWeightedFunction_apply_of_mem W _ hy,
    ballWeightedFunction_apply_of_mem W _ z'.2, hformula z' hz,
    hW (harrisBallCoordinates (a⁻¹, z)), hW z]
  exact congrArg (fun M : F →L[ℂ] F => M (f y)) (τ.trivialization_equivariance ha hz)

private theorem ballPolynomialVector_eval (p : MvPolynomial (Fin r) ℂ) (v : F) (z : D) :
    ballPolynomialVector p v z = MvPolynomial.eval z.val p • v := by
  change ContinuousMap.evalAlgHom ℂ ℂ z (MvPolynomial.aeval ballCoordinate p) • v = _
  rw [MvPolynomial.comp_aeval_apply, ← MvPolynomial.aeval_eq_eval]
  rfl

private theorem eval_monomial_phase (α : Fin r →₀ ℕ) (u : ℂ) (z : V) :
    MvPolynomial.eval (u • z) (MvPolynomial.monomial α 1) =
      u ^ α.degree * MvPolynomial.eval z (MvPolynomial.monomial α 1) := by
  rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial, one_mul, one_mul,
    Finsupp.degree_apply]
  simp only [Finsupp.prod, Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum]

private theorem ballInducedOperator_phase_monomial
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {u η : ℂ} (hu : ‖u‖ = 1) (hη : τ.toFun (ballPhaseMatrix r u) = η • 1)
    (α : Fin r →₀ ℕ) (v : F) :
    ballInducedOperator τ.stabilizerAction (ballPhaseMatrix_preserves hu)
        (ballPolynomialToLp W (MvPolynomial.monomial α 1) v) =
      (η * u ^ α.degree) • ballPolynomialToLp W (MvPolynomial.monomial α 1) v := by
  have hu₀ : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
  rw [ballPolynomialToLp_apply, ← map_smul]
  apply ballInducedOperator_ballWeightedToLp τ W hW
  intro z _
  have hy : (ballClosedCoordinates (inv_preserves (ballPhaseMatrix_preserves hu)) z).val =
      u • z.val := by
    change harrisBallCoordinates ((ballPhaseMatrix r u)⁻¹, z.val) = _
    rw [ballPhaseMatrix_inv hu₀, harrisBallCoordinates_ballPhaseMatrix, inv_inv]
  simp only [ContinuousMap.smul_apply, ballPolynomialVector_eval, ballLeviFactor_ballPhaseMatrix,
    hη, hy, eval_monomial_phase, _root_.smul_apply, one_apply_eq_self, smul_smul, mul_assoc]

/-- A scalar phase on the coefficient space acts on homogeneous degree `n`
by its scalar times the `n`th power of the phase. -/
theorem ballInducedOperator_phase_homogeneous
    (hW : ∀ z : V, W.toFun z = τ.toFun (ballLeviTrivialization z))
    {u η : ℂ} (hu : ‖u‖ = 1) (hη : τ.toFun (ballPhaseMatrix r u) = η • 1)
    {n : ℕ} {φ : L²} (hφ : φ ∈ ballHomogeneousDegree W n) :
    ballInducedOperator τ.stabilizerAction (ballPhaseMatrix_preserves hu) φ = (η * u ^ n) • φ := by
  let U := (ballInducedOperator τ.stabilizerAction (ballPhaseMatrix_preserves hu)).toLinearMap
  have hle : ballHomogeneousDegree W n ≤ U.eqLocus ((η * u ^ n) • LinearMap.id) := by
    refine iSup_le fun α => ?_
    rintro _ ⟨v, rfl⟩
    rw [LinearMap.mem_eqLocus]
    simpa only [U, LinearIsometry.coe_toLinearMap, LinearMap.smul_apply, LinearMap.id_apply,
      α.property] using ballInducedOperator_phase_monomial τ W hW hu hη α.val v
  simpa only [LinearMap.mem_eqLocus, U, LinearIsometry.coe_toLinearMap, LinearMap.smul_apply,
    LinearMap.id_apply] using hle hφ

end Langlands.Shimura
