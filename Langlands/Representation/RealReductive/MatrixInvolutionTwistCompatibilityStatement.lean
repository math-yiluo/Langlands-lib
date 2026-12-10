import Langlands.Representation.RealReductive.Pair

open Langlands.Shimura
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- An automorphism induced by inversion followed by an algebra involution commuting
with `R.dagger` restricts to the compact group and acts on both Lie algebras. The Lie
maps are compatible with the exponential, the compact subalgebra and the adjoint action. -/
def MatrixInvolutionTwistCompatibilityStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (σ : AlgebraInvolution ℝ 𝔸) (θ : G →* G),
    (∀ g, R.toUnits (θ g) = σ.inverseUnits (R.toUnits g)) →
    (∀ x, R.dagger (σ x) = σ (R.dagger x)) →
    ∃ (θK : R.maximalCompact →* R.maximalCompact)
      (D₀ : R.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra)
      (D : R.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra),
      (∀ k : R.maximalCompact, (θK k : G) = θ k) ∧
      (∀ X : R.lieAlgebra, (D₀ X : 𝔸) = -σ (X : 𝔸)) ∧
      (∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X) ∧
      (∀ X : R.lieAlgebra, θ (R.exp X) = R.exp (D₀ X)) ∧
      (∀ X ∈ R.harishChandraPair.kAlgebra, D X ∈ R.harishChandraPair.kAlgebra) ∧
      (∀ (k : R.maximalCompact) (X : R.complexLieAlgebra),
        D (R.harishChandraPair.ad k X) = R.harishChandraPair.ad (θK k) (D X))

end Langlands.RealReductive
