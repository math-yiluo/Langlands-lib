import Langlands.Representation.Archimedean.HarishChandraPair
import Langlands.Representation.Archimedean.WignerLemma

/-! # Wigner's lemma on the group-equivariant relative complex -/

set_option autoImplicit false

namespace Langlands.Archimedean

open scoped TensorProduct

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Wigner's lemma for the group-equivariant cochains of a Harish-Chandra pair.
Assume covariance of both coefficients and symmetry and invariance of the
Casimir tensor under the Lie algebra and the group. Invertibility of the
Casimir difference forces group-relative cohomology to vanish. -/
def EquivariantWignerStatement : Prop :=
  ∀ {K L : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L] (P : HarishChandraPair K L)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (ρ : Representation ℂ K V) (τ : Representation ℂ K W)
    (π : L →ₗ⁅ℂ⁆ Module.End ℂ V) (σ : L →ₗ⁅ℂ⁆ Module.End ℂ W),
    (∀ k X v, ρ k (π X v) = π (P.ad k X) (ρ k v)) →
    (∀ k X w, τ k (σ X w) = σ (P.ad k X) (τ k w)) →
    ∀ {ι : Type*} [Fintype ι] (a b : ι → L),
    (∑ j, a j ⊗ₜ[ℂ] b j = ∑ j, b j ⊗ₜ[ℂ] a j) →
    (∀ X : L, ∑ j, (⁅X, a j⁆ ⊗ₜ[ℂ] b j + a j ⊗ₜ[ℂ] ⁅X, b j⁆) = 0) →
    (∀ k : K, ∑ j, P.ad k (a j) ⊗ₜ[ℂ] P.ad k (b j) = ∑ j, a j ⊗ₜ[ℂ] b j) →
    Function.Bijective (casimirDifference a b π σ) →
    ∀ q : ℕ, Subsingleton (P.tensorCohomology ρ π τ σ q)

end Langlands.Archimedean
