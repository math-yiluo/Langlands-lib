import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FreeModule.Basic

/-! # Consecutive occurrences from the exterior action -/

namespace Langlands.Algebra

universe u v w

/-- Algebraic step from Ngô 7.4.10 to 7.3.2. An action by generators of degree `-1`
on a nonzero free module gives a full interval of nonzero degrees. Only generation by
the pieces of the grading is needed. -/
def ExteriorAmplitudeStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V] [Module.Finite F V]
    (M : Type w) [AddCommGroup M] [Module F M] [Module (ExteriorAlgebra F V) M]
    [IsScalarTower F (ExteriorAlgebra F V) M] [Nontrivial M]
    [Module.Free (ExteriorAlgebra F V) M] (G : ℤ → Submodule F M),
    (⨆ n, G n) = ⊤ →
    (∀ (v : V) (n : ℤ) (m : M), m ∈ G n → (ExteriorAlgebra.ι F v) • m ∈ G (n - 1)) →
    ∃ n : ℤ, ∀ j : ℕ, j ≤ Module.finrank F V → G (n - j) ≠ ⊥

end Langlands.Algebra
