import Langlands.Shimura.Unitary.HarrisBallCoordinateDerivative
import Langlands.Shimura.Unitary.HarrisBallPolynomialAction
import Mathlib.Algebra.MvPolynomial.PDeriv

/-! # Polynomial derivatives for the fractional transformation on the ball -/

noncomputable section

open Matrix Fin

set_option autoImplicit false

namespace Langlands

theorem hasDerivAt_mvPolynomial_aeval
    {𝕜 S R ι : Type*} [NontriviallyNormedField 𝕜] [CommSemiring S]
    [NormedCommRing R] [NormedAlgebra 𝕜 R] [Algebra S R] [Fintype ι]
    {x : 𝕜 → ι → R} {v : ι → R} {t₀ : 𝕜}
    (hx : ∀ i, HasDerivAt (fun t => x t i) (v i) t₀) (p : MvPolynomial ι S) :
    HasDerivAt (fun t => MvPolynomial.aeval (x t) p)
      (∑ i, MvPolynomial.aeval (x t₀) (MvPolynomial.pderiv i p) * v i) t₀ := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a =>
    simpa using hasDerivAt_const t₀ (algebraMap S R a)
  | add p q hp hq =>
    simpa only [map_add, add_mul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p j hp =>
    have h := hp.fun_mul (hx j)
    rw [show (∑ i, MvPolynomial.aeval (x t₀)
        (MvPolynomial.pderiv i (p * MvPolynomial.X j)) * v i) =
        (∑ i, MvPolynomial.aeval (x t₀) (MvPolynomial.pderiv i p) * v i) * x t₀ j +
          MvPolynomial.aeval (x t₀) p * v j by
      simp only [MvPolynomial.pderiv_mul, map_add, map_mul, MvPolynomial.aeval_X,
        add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_mul]
      congr 1
      · exact Finset.sum_congr rfl (fun i _ => mul_right_comm _ _ _)
      · simp [MvPolynomial.pderiv_X, Pi.single_apply, apply_ite, ite_mul]]
    simpa only [map_mul, MvPolynomial.aeval_X] using h

namespace Shimura

variable {r : ℕ}

local notation "A" => Matrix (Fin (r + 1)) (Fin (r + 1)) ℂ
local notation "Q" => C(HarrisClosedBall r, ℂ)
local notation "P" => MvPolynomial (Fin r) ℂ
local notation "J" => signatureMatrix (r + 1) r

open MvPolynomial in
private def ballAffinePolynomial (X : A) (i : Fin (r + 1)) : P :=
  ∑ j : Fin (r + 1), C (X i j) * Fin.lastCases 1 (fun k : Fin r => MvPolynomial.X k) j

/-- Polynomial giving the tangent to one fractional coordinate at the identity. -/
def ballCoordinateTangentPolynomial (X : A) (i : Fin r) : P :=
  ballAffinePolynomial X i.castSucc -
    MvPolynomial.X i * ballAffinePolynomial X (last r)

/-- Polynomial giving one entry of the tangent to the Levi factor at the identity. -/
def ballLeviTangentPolynomialEntry (X : A) (i j : Fin (r + 1)) : P :=
  Fin.lastCases (Fin.lastCases (ballAffinePolynomial X (last r)) (fun _ => 0) j)
    (fun i' => Fin.lastCases 0 (fun j' =>
      MvPolynomial.C (X i'.castSucc j'.castSucc) -
        MvPolynomial.X i' * MvPolynomial.C (X (last r) j'.castSucc)) j) i

private theorem aeval_ballAffinePolynomial (X : A) (i : Fin (r + 1)) :
    MvPolynomial.aeval ballCoordinate (ballAffinePolynomial X i) = ballAffineCoordinate X i := by
  simp only [ballAffinePolynomial, ballAffineCoordinate, map_sum, map_mul, MvPolynomial.aeval_C,
    Algebra.smul_def]
  apply Finset.sum_congr rfl
  intro j _
  induction j using Fin.lastCases <;> simp

@[simp] theorem aeval_ballCoordinateTangentPolynomial (X : A) (i : Fin r) :
    MvPolynomial.aeval ballCoordinate (ballCoordinateTangentPolynomial X i) =
      ballCoordinateTangent X i := by
  simp [ballCoordinateTangentPolynomial, ballCoordinateTangent, aeval_ballAffinePolynomial]

@[simp] theorem aeval_ballLeviTangentPolynomialEntry (X : A) (i j : Fin (r + 1)) :
    MvPolynomial.aeval ballCoordinate (ballLeviTangentPolynomialEntry X i j) =
      ballLeviTangentEntry X i j := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [ballLeviTangentPolynomialEntry, ballLeviTangentEntry, aeval_ballAffinePolynomial]

/-- The derivative of pulling back a polynomial by the fractional action. -/
def ballPullbackTangent (X : A) (p : P) : P :=
  ∑ i, MvPolynomial.pderiv i p * ballCoordinateTangentPolynomial X i

theorem hasDerivAt_ballPolynomial_comp_closedCoordinates {a : ℝ → A} {X : A}
    (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0) (p : P) :
    HasDerivAt (fun t => (MvPolynomial.aeval ballCoordinate p : Q).comp (ballClosedCoordinates (hm t)))
      (MvPolynomial.aeval ballCoordinate (ballPullbackTangent X p)) 0 := by
  let g (t : ℝ) (i : Fin r) := (ballCoordinate i).comp (ballClosedCoordinates (hm t))
  have hg (i : Fin r) : HasDerivAt (fun t => g t i) (ballCoordinateTangent X i) 0 :=
    hasDerivAt_ballClosedCoordinates_entry hm h0 ha i
  have hg₀ : g 0 = ballCoordinate := by
    funext i
    ext z
    simp [g, ballClosedCoordinates, ballCoordinate, h0]
  have hd := hasDerivAt_mvPolynomial_aeval hg p
  rw [hg₀] at hd
  simp only [ballPullbackTangent, map_sum, map_mul, aeval_ballCoordinateTangentPolynomial]
  apply hd.congr_of_eventuallyEq
  filter_upwards [] with t
  exact MvPolynomial.comp_aeval_apply ballCoordinate
    (ContinuousMap.compRightAlgHom ℂ ℂ (ballClosedCoordinates (hm t))) p

/-- The entries of the Levi factor at the inverse image and of its inverse,
as functions on the closed ball. -/
def ballClosedLeviEntries {a : A} (ha : star a * J * a = J) :
    BallLeviVariable r → Q :=
  Sum.elim
    (fun ij => (ballClosedLeviFactorEntry ha ij.1 ij.2).comp (ballClosedCoordinates (inv_preserves ha)))
    (fun ij => ballClosedLeviFactorEntry (inv_preserves ha) ij.1 ij.2)

theorem ballClosedLeviEntries_apply {a : A} (ha : star a * J * a = J)
    (z : HarrisClosedBall r) (i : BallLeviVariable r) :
    ballClosedLeviEntries ha i z =
      ballLeviEntries (ballLeviFactor a (ballClosedCoordinates (inv_preserves ha) z).val) i := by
  cases i with
  | inl ij => exact ballClosedLeviFactorEntry_apply ha _ _ (ballClosedCoordinates (inv_preserves ha) z)
  | inr ij =>
    let b := ballClosedCoordinates (inv_preserves ha) z
    have h := ballLeviFactor_mul (ballDenom_ne_zero_on_closedBall (inv_preserves ha) z.property)
      (ballDenom_ne_zero_on_closedBall ha b.property)
    rw [Matrix.mul_nonsing_inv _ (det_ne_zero_of_preserves ha).isUnit, ballLeviFactor_one] at h
    have hinv : (ballLeviFactor a b.val)⁻¹ = ballLeviFactor a⁻¹ z.val :=
      Matrix.inv_eq_right_inv h.symm
    change ballClosedLeviFactorEntry (inv_preserves ha) ij.1 ij.2 z =
      (ballLeviFactor a b.val)⁻¹ ij.1 ij.2
    rw [ballClosedLeviFactorEntry_apply, hinv]

private def ballLeviEntriesTangentPolynomial (X : A) : BallLeviVariable r → P :=
  Sum.elim (fun ij => ballLeviTangentPolynomialEntry X ij.1 ij.2)
    (fun ij => ballLeviTangentPolynomialEntry (-X) ij.1 ij.2)

/-- The polynomial tangent of a regular scalar function of a Levi factor
evaluated at the inverse image, with the function specified by a polynomial
in the entries of the factor and its inverse. -/
def ballLeviEvaluationTangent (X : A) (q : MvPolynomial (BallLeviVariable r) ℂ) : P :=
  ∑ i, MvPolynomial.C (MvPolynomial.eval (ballLeviEntries (1 : A)) (MvPolynomial.pderiv i q)) *
    ballLeviEntriesTangentPolynomial X i

theorem hasDerivAt_ballClosedLeviEntries_aeval {a : ℝ → A} {X : A}
    (hm : ∀ t, star (a t) * J * a t = J)
    (h0 : a 0 = 1) (ha : ∀ i j, HasDerivAt (fun t => a t i j) (X i j) 0)
    (hi : ∀ i j, HasDerivAt (fun t => (a t)⁻¹ i j) ((-X) i j) 0)
    (q : MvPolynomial (BallLeviVariable r) ℂ) :
    HasDerivAt (fun t => MvPolynomial.aeval (ballClosedLeviEntries (hm t)) q)
      (MvPolynomial.aeval ballCoordinate (ballLeviEvaluationTangent X q)) 0 := by
  have hd (i : BallLeviVariable r) :
      HasDerivAt (fun t => ballClosedLeviEntries (hm t) i)
        (MvPolynomial.aeval ballCoordinate (ballLeviEntriesTangentPolynomial X i)) 0 := by
    cases i with
    | inl ij =>
      simpa only [ballClosedLeviEntries, ballLeviEntriesTangentPolynomial, Sum.elim_inl,
        aeval_ballLeviTangentPolynomialEntry] using
        hasDerivAt_ballClosedLeviFactorEntry_at_inverse hm h0 ha hi ij.1 ij.2
    | inr ij =>
      simpa only [ballClosedLeviEntries, ballLeviEntriesTangentPolynomial, Sum.elim_inr,
        aeval_ballLeviTangentPolynomialEntry] using
        hasDerivAt_ballClosedLeviFactorEntry (fun t => inv_preserves (hm t)) (by simp [h0]) hi ij.1 ij.2
  have hz : ballClosedLeviEntries (hm 0) = (algebraMap ℂ Q) ∘ ballLeviEntries (1 : A) := by
    funext i
    ext z
    simp [ballClosedLeviEntries_apply, h0]
  have hq (p : MvPolynomial (BallLeviVariable r) ℂ) :
      MvPolynomial.aeval (ballClosedLeviEntries (hm 0)) p =
        algebraMap ℂ Q (MvPolynomial.eval (ballLeviEntries (1 : A)) p) := by
    rw [hz]
    exact (MvPolynomial.comp_aeval_apply (ballLeviEntries (1 : A)) (Algebra.ofId ℂ Q) p).symm
  simpa only [ballLeviEvaluationTangent, map_sum, map_mul, MvPolynomial.aeval_C, hq] using
    hasDerivAt_mvPolynomial_aeval hd q

end Shimura
end Langlands
