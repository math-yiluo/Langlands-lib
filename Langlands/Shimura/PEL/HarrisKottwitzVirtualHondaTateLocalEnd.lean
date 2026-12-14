import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Algebra.Algebra.Rat
import Mathlib.Data.Matrix.Basic

/-! # Local splitting from a field centralizer comparison -/

set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- A faithful realization as a field centralizer over L splits the algebra
at every common overfield of L and the coefficient field. -/
def VirtualLocalEndStatement {M L C V : Type} [Field M] [Algebra ℚ M] [FiniteDimensional ℚ M]
    [Field L] [Algebra ℚ L] [Ring C] [Algebra ℚ C] [Algebra M C] [IsScalarTower ℚ M C]
    [AddCommGroup V] [Module L V] [FiniteDimensional L V]
    (F : L ⊗[ℚ] C →ₐ[L] Module.End L V) (W : Type) [Field W] [Algebra M W] [Algebra L W] : Prop :=
  Function.Injective F →
  (∀ T, (∀ a : M, Commute (F (1 ⊗ₜ[ℚ] algebraMap M C a)) T) → T ∈ F.range) →
  ∃ n : ℕ, Nonempty (W ⊗[M] C ≃ₐ[W] Matrix (Fin n) (Fin n) W)

end Langlands.Shimura.PEL.KottwitzPointCount
