import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # The smooth automorphism associated to an algebra involution -/

noncomputable section

namespace Langlands.RealReductive

open Langlands.Shimura

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- An algebra involution commuting with the positive involution and inducing `θ(g) = s(g)⁻¹`
gives a smooth involution preserving `K`. Its real Lie algebra map is `X ↦ -s(X)`, preserves the
two Cartan subspaces, and intertwines the adjoint actions. -/
def SmoothInvolutionStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (s : AlgebraInvolution ℝ 𝔸), (∀ a, s (R.dagger a) = R.dagger (s a)) →
  ∀ (θ : G →* G), (∀ g, R.toUnits (θ g) = (s.units (R.toUnits g))⁻¹) →
  ∃ (σ : R.SmoothKAutomorphism) (D : R.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra),
    (∀ g, σ.toMulEquiv g = θ g) ∧
    Function.Involutive σ.toMulEquiv ∧
    (∀ X, (D X : 𝔸) = -s (X : 𝔸)) ∧
    Function.Involutive D ∧
    (∀ X, σ.toMulEquiv (R.exp X) = R.exp (D X)) ∧
    (∀ X ∈ R.realKAlgebra, D X ∈ R.realKAlgebra) ∧
    (∀ X ∈ R.pSpace, D X ∈ R.pSpace) ∧
    ∀ g X, D (R.adjoint g X) = R.adjoint (σ.toMulEquiv g) (D X)

end Langlands.RealReductive
