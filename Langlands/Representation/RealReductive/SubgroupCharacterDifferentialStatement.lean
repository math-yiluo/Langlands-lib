import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # The infinitesimal character of a closed subgroup -/

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

/-- A continuous unitary character of a closed subgroup has a real frequency
functional on its one-parameter subgroups, extended to the ambient algebra.
It vanishes on brackets of generators of such subgroups. -/
def SubgroupCharacterDifferential : Prop :=
  ∀ {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup 𝔸 G) (U : Subgroup G) (χ : U →* ℂˣ),
    IsClosed (U : Set G) → Continuous (fun g => (χ g : ℂ)) → (∀ g, ‖(χ g : ℂ)‖ = 1) →
    ∃ f : R.lieAlgebra →ₗ[ℝ] ℝ,
      (∀ (X : R.lieAlgebra) (a : ℝ → U), (∀ t, (a t : G) = R.exp (t • X)) →
        (∀ t : ℝ, (χ (a t) : ℂ) = Complex.exp ((t : ℂ) * (f X * Complex.I))) ∧
        HasDerivAt (fun t => (χ (a t) : ℂ)) (f X * Complex.I) 0) ∧
      ∀ X Y : R.lieAlgebra, (∀ t : ℝ, R.exp (t • X) ∈ U) →
        (∀ t : ℝ, R.exp (t • Y) ∈ U) → f ⁅X, Y⁆ = 0

end Langlands.RealReductive.RealReductiveGroup
