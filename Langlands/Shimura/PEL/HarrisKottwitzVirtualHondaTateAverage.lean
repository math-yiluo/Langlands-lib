import Langlands.Shimura.Unitary.Involution
import Mathlib.LinearAlgebra.QuadraticForm.Basic

/-! # Positive averaging for the right regular representation -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A positive orthogonal expansion that transfers right multiplication to
its adjoint in an arbitrary vector-valued bilinear pairing. -/
def VirtualAverageStatement {A : Type} [Ring A] [Nontrivial A] [Algebra ℚ A]
    [FiniteDimensional ℚ A] (σ : AlgebraInvolution ℚ A) (τ : A →ₗ[ℚ] ℚ) : Prop :=
  (∀ x, x ≠ 0 → 0 < τ (x * σ x)) →
  ∃ (b : Module.Basis (Fin (Module.finrank ℚ A)) ℚ A)
    (c : Fin (Module.finrank ℚ A) → ℚ), (∀ i, 0 < c i) ∧
    ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (T : A →ₗ[ℚ] A →ₗ[ℚ] V) (a : A),
      ∑ i, c i • T (b i * a) (b i) = ∑ i, c i • T (b i) (b i * σ a)

end Langlands.Shimura.PEL.KottwitzPointCount
