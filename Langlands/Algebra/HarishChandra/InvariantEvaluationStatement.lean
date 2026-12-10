import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.SymmetricAlgebra.Basic

/-! # Evaluation of invariant polynomials and finite orbits -/

set_option autoImplicit false

universe u v w

namespace Langlands.Algebra

open Module

/-- Invariant polynomials distinguish the orbits of a finite group acting on a dual space. -/
def InvariantEvaluationStatement : Prop :=
  ∀ (k : Type u) [Field k] [Infinite k] (V : Type v) [AddCommGroup V] [Module k V]
    [IsReflexive k V] (W : Type w) [Group W] [Finite W]
    (action : W →* (Dual k V ≃ₗ[k] Dual k V)) (x y : Dual k V),
      (∀ q : SymmetricAlgebra k V,
        (∀ (s : W) (ξ : Dual k V), SymmetricAlgebra.lift (action s ξ) q =
          SymmetricAlgebra.lift ξ q) →
        SymmetricAlgebra.lift x q = SymmetricAlgebra.lift y q) ↔
        ∃ s : W, action s x = y

end Langlands.Algebra
