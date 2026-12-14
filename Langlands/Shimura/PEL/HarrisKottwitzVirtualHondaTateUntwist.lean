import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTateDescent
import Langlands.Shimura.Unitary.Involution

/-! # Removing a field norm from semilinear descent -/

set_option autoImplicit false
open Langlands.BaseChange
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A field norm cancels the inverse scalar in the period of a semilinear
operator, allowing a commuting algebra action to descend faithfully. -/
def VirtualNormDescentStatement {L J V C M : Type} [Field L] [CharZero L] [Field J] [CharZero J]
    [Algebra L J] [AddCommGroup V] [Module J V] [Module L V] [IsScalarTower L J V]
    [FiniteDimensional J V] [Ring C] [Algebra L C] [Field M] [Algebra ℚ M]
    (σ : J ≃ₐ[L] J) (r : ℕ) (D : AddMonoid.End V) (F : C →ₐ[L] Module.End J V)
    (u : J ⊗[ℚ] M →ₐ[J] Module.End J V) (g : M) : Prop :=
  IsCyclicAlgebra σ r → (∀ a x, D (a • x) = σ a • D x) →
  (∀ x, u (1 ⊗ₜ[ℚ] g) ((D ^ r) x) = x) → (∀ m x, D (u (1 ⊗ₜ[ℚ] m) x) = u (1 ⊗ₜ[ℚ] m) (D x)) →
  Function.Injective F → (∀ c x, D (F c x) = F c (D x)) → (∀ c m, Commute (F c) (u (1 ⊗ₜ[ℚ] m))) →
  (∃ b : J ⊗[ℚ] M, ((List.range r).map fun i =>
    AlgebraInvolution.changeCoefficients ((σ.restrictScalars ℚ) ^ i).toAlgHom b).prod =
      (1 : J) ⊗ₜ[ℚ] g) →
  ∃ S : Submodule L V, FiniteDimensional L S ∧ Module.finrank L S = Module.finrank J V ∧
    ∃ G : C →ₐ[L] Module.End L S, Function.Injective G ∧ ∀ c x, (G c x).val = F c x.val

end Langlands.Shimura.PEL.KottwitzPointCount
