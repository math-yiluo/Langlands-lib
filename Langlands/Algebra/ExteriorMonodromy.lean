import Mathlib.LinearAlgebra.ExteriorAlgebra.Basic
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

/-! # Homogeneous equivariant generators for a free exterior module -/

namespace Langlands.Algebra

open scoped TensorProduct

universe u v w z

/-- A graded representation free over an exterior algebra admits a homogeneous
invariant generating space if its pieces are semisimple and the generators act
equivariantly in degree `-1`. -/
def ExteriorMonodromyStatement : Prop :=
  ∀ (F : Type u) [Field F] (V : Type v) [AddCommGroup V] [Module F V] [Module.Finite F V],
    let A := ExteriorAlgebra F V
    ∀ (M : Type w) [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
      [Module.Free A M] (G : Type z) [Group G] (τ : Representation F G V)
      (ρ : Representation F G M) (ℳ : ℤ → Subrepresentation ρ)
      [DirectSum.Decomposition (fun k => (ℳ k).toSubmodule)],
      (∀ k, Representation.IsSemisimpleRepresentation (ℳ k).toRepresentation) →
      (∀ (v : V) (k : ℤ) (x : M), x ∈ (ℳ k).toSubmodule →
        ExteriorAlgebra.ι F v • x ∈ (ℳ (k - 1)).toSubmodule) →
      (∀ (g : G) (v : V) (x : M),
        ρ g (ExteriorAlgebra.ι F v • x) = ExteriorAlgebra.ι F (τ g v) • ρ g x) →
      ∃ (E : Subrepresentation ρ) (μ : (A ⊗[F] E.toSubmodule) ≃ₗ[A] M),
        E.toSubmodule.IsHomogeneous (fun k => (ℳ k).toSubmodule) ∧
        (∀ a x, μ (a ⊗ₜ[F] x) = a • (x : M)) ∧
        (∀ g t, μ (TensorProduct.map (ExteriorAlgebra.map (τ g)).toLinearMap
          (E.toRepresentation g) t) = ρ g (μ t)) ∧
        ∀ k : ℤ,
          (Submodule.span F {t | ∃ (p : ℕ) (j : ℤ) (a : ⋀[F]^p V) (x : E.toSubmodule),
              j - p = k ∧ (x : M) ∈ (ℳ j).toSubmodule ∧ t = a.val ⊗ₜ[F] x}).map
            (μ.toLinearMap.restrictScalars F) = (ℳ k).toSubmodule

end Langlands.Algebra
