import Langlands.AbelianVariety.FiniteField.HondaTateStatement

/-! # Annihilators of a matrix twist of Frobenius -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open Polynomial

/-- Twist a rational endomorphism by a rational matrix. Each product of a
root of its minimal polynomial and a left eigenvalue of the matrix is a
root of every rational annihilator of the resulting block matrix. -/
def VirtualTwistSpectrumStatement (B : Type) [Ring B] [Algebra ℚ B] (b : B)
    (m : ℕ) (T : Matrix (Fin m) (Fin m) ℚ) (α β : ℂ) : Prop :=
  aeval α (minpoly ℚ b) = 0 →
  (∃ x : Fin m → ℂ, x ≠ 0 ∧ ∀ j, (∑ i, x i * (T i j : ℂ)) = β * x j) →
  ∀ f : ℚ[X], aeval (Matrix.of fun i j => T i j • b) f = 0 → aeval (α * β) f = 0

end Langlands.Shimura.PEL.KottwitzPointCount
