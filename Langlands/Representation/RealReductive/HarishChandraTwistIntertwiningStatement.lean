import Langlands.Representation.RealReductive.HarishChandraModule

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

/-- An intertwiner of Fréchet representations restricts to intertwine the compact and
complex Lie actions on Harish-Chandra vectors when the twist respects the compact
inclusion and the exponential. The action on the source is pulled back by the twist. -/
def HarishChandraTwistIntertwiningStatement : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
    [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (θ : G →* G) (θK : R.maximalCompact →* R.maximalCompact)
    (D₀ : R.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (D : R.complexLieAlgebra →ₗ[ℂ] R.complexLieAlgebra),
    (∀ k : R.maximalCompact, (θK k : G) = θ k) →
    (∀ X : R.lieAlgebra, θ (R.exp X) = R.exp (D₀ X)) →
    (∀ X : R.lieAlgebra, D ((1 : ℂ) ⊗ₜ[ℝ] X) = (1 : ℂ) ⊗ₜ[ℝ] D₀ X) →
    ∀ (π : FrechetRepresentation.{v, w} G)
      (ρ : Representation ℂ R.maximalCompact (harishChandraSpace R π))
      (dπ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R π)),
      IsHarishChandraModuleOf R π ρ dπ →
    ∀ (A : π.Space →L[ℂ] π.Space)
      (AK : harishChandraSpace R π →ₗ[ℂ] harishChandraSpace R π),
      (∀ g x, A (π.action (θ g) x) = π.action g (A x)) →
      (∀ x, (AK x : π.Space) = A (x : π.Space)) →
      (∀ k x, AK (ρ (θK k) x) = ρ k (AK x)) ∧
      (∀ Y x, AK (dπ (D Y) x) = dπ Y (AK x))

end Langlands.RealReductive
