import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.RingTheory.PowerSeries.Basic

/-! # Coefficient coordinates for affine jets -/

noncomputable section

namespace Langlands.AffineJet

variable {J I k : Type*}

/-- Keep coefficients of degrees strictly below `N`. -/
def truncate [CommRing k] (N : ℕ) (x : J → PowerSeries k) : J × Fin N → k :=
  fun ji => PowerSeries.coeff ji.2.val (x ji.1)

/-- The representative with all remaining coefficients zero. -/
def lift [CommRing k] {N : ℕ} (z : J × Fin N → k) : J → PowerSeries k :=
  fun j => PowerSeries.mk fun i => if h : i < N then z (j, ⟨i, h⟩) else 0

/-- Projection to a shorter jet. -/
def project {M N : ℕ} (h : M ≤ N) (z : J × Fin N → k) : J × Fin M → k :=
  fun ji => z (ji.1, Fin.castLE h ji.2)

/-- Saturation at level `N`, including level zero for use in truncation identities. -/
def Admissible [CommRing k] (N : ℕ) (S : Set (J → PowerSeries k)) : Prop :=
  S = truncate N ⁻¹' (truncate N '' S)

/-- Coefficient truncation, congruence and the projection rule for cylinders. -/
def TruncationStatement : Prop :=
  ∀ (k J : Type*) [CommRing k] (M N : ℕ),
    Function.RightInverse (lift (J := J) (k := k)) (truncate N) ∧
    (∀ x y : J → PowerSeries k, truncate N x = truncate N y ↔
      ∀ j, PowerSeries.X ^ N ∣ x j - y j) ∧
    ∀ h : M ≤ N, (∀ x : J → PowerSeries k, project h (truncate N x) = truncate M x) ∧
      ∀ S : Set (J → PowerSeries k), Admissible M S →
        Admissible N S ∧ truncate N '' S = project h ⁻¹' (truncate M '' S)

/-- Evaluation of a tuple of polynomials on arcs. -/
def evalArc [CommRing k] (f : I → MvPolynomial J (PowerSeries k))
    (x : J → PowerSeries k) : I → PowerSeries k :=
  fun i => MvPolynomial.eval x (f i)

/-- Polynomials in the input jet variables obtained by evaluating at the universal jet. -/
def jetPolynomials [CommRing k] (N : ℕ) (f : I → MvPolynomial J (PowerSeries k)) :
    I × Fin N → MvPolynomial (J × Fin N) k :=
  truncate N (evalArc (fun i => MvPolynomial.map (PowerSeries.map MvPolynomial.C) (f i))
    (lift MvPolynomial.X))

/-- Evaluation on jets over the coefficient ring. -/
def evalJet [CommRing k] (N : ℕ) (f : I → MvPolynomial J (PowerSeries k))
    (z : J × Fin N → k) : I × Fin N → k :=
  fun i => MvPolynomial.eval z (jetPolynomials N f i)

/-- The polynomial coordinate map on jets represents truncation after evaluation,
including after extension of the coefficient ring. -/
def PolynomialTruncationStatement : Prop :=
  ∀ (k J I : Type*) [CommRing k] (N : ℕ) (f : I → MvPolynomial J (PowerSeries k)),
    (∀ x : J → PowerSeries k, evalJet N f (truncate N x) = truncate N (evalArc f x)) ∧
    ∀ (K : Type*) [CommRing K] (φ : k →+* K) (x : J → PowerSeries K) (i : I × Fin N),
      MvPolynomial.eval₂ φ (truncate N x) (jetPolynomials N f i) =
        truncate N (evalArc (fun a => MvPolynomial.map (PowerSeries.map φ) (f a)) x) i

end Langlands.AffineJet
