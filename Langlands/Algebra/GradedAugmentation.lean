import Mathlib.Algebra.Algebra.Operations
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.RepresentationTheory.Semisimple
import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Submodule

/-! # Graded invariant generators at an augmentation -/

namespace Langlands.Algebra

open scoped TensorProduct

universe u v w z

/-- For an algebra graded in bounded nonpositive degrees with scalar degree zero,
a compatible representation that is semisimple in each degree admits a graded
invariant complement to the augmentation multiples. Multiplication on the
induced module intertwines the diagonal action and respects the grading. -/
def GradedAugmentationStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Nontrivial A] [Algebra F A]
    (𝒜 : ℤ → Submodule F A) [GradedAlgebra 𝒜]
    (M : Type w) [AddCommGroup M] [Module F M] [Module A M] [IsScalarTower F A M]
    (G : Type z) [Group G] (σ : G →* (A ≃ₐ[F] A)) (ρ : Representation F G M)
    (ℳ : ℤ → Subrepresentation ρ) [DirectSum.Decomposition (fun k => (ℳ k).toSubmodule)],
    𝒜 0 = 1 → (∀ i > 0, 𝒜 i = ⊥) → (∃ d : ℤ, ∀ i < d, 𝒜 i = ⊥) →
    (∀ i k : ℤ, 𝒜 i • (ℳ k).toSubmodule ≤ (ℳ (i + k)).toSubmodule) →
    (∀ (g : G) (i : ℤ) (a : A), a ∈ 𝒜 i → σ g a ∈ 𝒜 i) →
    (∀ (g : G) (a : A) (x : M), ρ g (a • x) = σ g a • ρ g x) →
    (∀ k, Representation.IsSemisimpleRepresentation (ℳ k).toRepresentation) →
    ∃ (ε : A →ₐ[F] F) (E : Subrepresentation ρ),
      ε.toLinearMap.ker = ⨆ i : ℤ, ⨆ _ : i < 0, 𝒜 i ∧
      IsNilpotent ε.toLinearMap.ker ∧
      E.toSubmodule.IsHomogeneous (fun k => (ℳ k).toSubmodule) ∧
      IsCompl E.toSubmodule (ε.toLinearMap.ker • (⊤ : Submodule F M)) ∧
      ∀ μ : (A ⊗[F] E.toSubmodule) →ₗ[A] M,
        (∀ a x, μ (a ⊗ₜ[F] x) = a • (x : M)) →
        (∀ g t, μ (TensorProduct.map (σ g).toLinearMap (E.toRepresentation g) t) = ρ g (μ t)) ∧
        ∀ k : ℤ,
          (Submodule.span F {t | ∃ (i j : ℤ) (a : A) (x : E.toSubmodule),
              i + j = k ∧ a ∈ 𝒜 i ∧ (x : M) ∈ (ℳ j).toSubmodule ∧ t = a ⊗ₜ[F] x}).map
            (μ.restrictScalars F) = (ℳ k).toSubmodule ⊓ (μ.restrictScalars F).range

end Langlands.Algebra
