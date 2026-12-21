import Langlands.Stabilization.Coefficient.SimpleTwist
import Langlands.Shimura.Unitary.KottwitzDualGroup

/-! # The symplectic fixed group of the pinned involution -/

noncomputable section

namespace Langlands.Stabilization.Coefficient

open Endoscopy.Parameter Shimura.KottwitzDual Matrix

/-- Symplectic matrices for the alternating antidiagonal of Arthur (1.2.1). -/
def pinnedSymplectic (n : ℕ) : Set (ComplexGL n) :=
  {x | x.val * signedAntidiagonal n ℂ * x.valᵀ = signedAntidiagonal n ℂ}

/-- The full fixed subgroup is connected and its centralizer consists of scalars. -/
def EvenGLFixedStatement : Prop :=
  ∀ n : ℕ, 0 < n → Even n →
    ConnectedSpace (ComplexGL n) ∧
    (∀ g : ComplexGL n, twist n ℂ g = g ↔ g ∈ pinnedSymplectic n) ∧
    IsConnected (pinnedSymplectic n) ∧
    ∀ g : ComplexGL n, g ∈ Subgroup.centralizer (pinnedSymplectic n) ↔
      ∃ z : ℂˣ, g = GeneralLinearGroup.scalar (Fin n) z

end Langlands.Stabilization.Coefficient
