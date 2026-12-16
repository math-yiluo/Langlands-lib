import Mathlib.Algebra.Algebra.Operations
import Mathlib.Algebra.Module.Projective

/-! # Generators lifted through a nilpotent augmentation ideal -/

open scoped TensorProduct

namespace Langlands.Algebra

universe u v w

/-- A complement to augmentation multiples in a projective left module
induces a tensor decomposition by the given action. -/
def AugmentationFreeStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A] (ε : A →ₐ[F] F)
    (M : Type w) [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    [Module.Projective A M] (E : Submodule F M),
    IsNilpotent (LinearMap.ker ε.toLinearMap) →
    IsCompl E (LinearMap.ker ε.toLinearMap • (⊤ : Submodule F M)) →
    ∃ μ : (A ⊗[F] E) ≃ₗ[A] M, ∀ (a : A) (x : E), μ (a ⊗ₜ[F] x) = a • (x : M)

end Langlands.Algebra
