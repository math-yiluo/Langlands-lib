import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-! # A uniform monic equation for powers of the torus Laplacian -/
noncomputable section
set_option autoImplicit false
open MvPolynomial
namespace Langlands.Stabilization.Local.Archimedean
universe v

/-- The positive sum of squares of the coordinate derivations, in orthonormal coordinates. -/
def laplacianSymbol (n : ℕ) : MvPolynomial (Fin n) ℂ := ∑ i, X i ^ 2

/-- Symbol of the formal transpose for the bilinear pairing. -/
def transposeSymbol (n : ℕ) : MvPolynomial (Fin n) ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  aeval (fun i => -X i)

/-- Hypotheses on the image of the restricted Harish-Chandra map. -/
def FiniteCentreImage {n : ℕ} {Z : Type v} (hc : Z → MvPolynomial (Fin n) ℂ) : Prop :=
  ∃ A : Subalgebra ℂ (MvPolynomial (Fin n) ℂ), (A : Set _) = Set.range hc ∧
    Module.Finite A (MvPolynomial (Fin n) ℂ) ∧ ∀ p ∈ A, transposeSymbol n p ∈ A

/-- IX.8.7 (5) with formally self-transpose coefficients, indexed by `i = r - j`. -/
def LaplacianPowersStatement : Prop :=
  ∀ {n : ℕ} {Z : Type v} (hc : Z → MvPolynomial (Fin n) ℂ), FiniteCentreImage hc →
    ∃ r : ℕ, 0 < r ∧ ∀ m : ℕ, ∃ z : ℕ → Z,
      (∀ i, transposeSymbol n (hc (z i)) = hc (z i)) ∧
      laplacianSymbol n ^ (m * r) = ∑ i ∈ Finset.range r, hc (z i) * laplacianSymbol n ^ (m * i)

end Langlands.Stabilization.Local.Archimedean
