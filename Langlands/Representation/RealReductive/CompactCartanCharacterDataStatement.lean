import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # The compact Cartan and its character formula data -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The compact Cartan subgroup contains the exponentials from its Lie algebra, and its
normalizer preserves the Cartan subalgebra. The roots are finite, and a regular parameter
selects a positive system. The identity term in the character formula has differential
`λ - ρ` for that choice of roots. -/
def CompactCartanCharacterDataStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
    (∀ X : 𝔱, R.exp (X : R.lieAlgebra) ∈ R.compactCartanSubgroup 𝔱) ∧
    (∀ n ∈ weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱),
      ∀ X ∈ 𝔱, R.adjoint n X ∈ 𝔱) ∧
    (Set.Finite {α : 𝔱 →ₗ[ℝ] ℂ | R.IsRoot 𝔱 α}) ∧
    (∀ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsRegularParameter 𝔱 lam →
      R.IsPositiveSystem 𝔱 (R.positiveRootsOfForm 𝔱 lam)) ∧
    ∀ (lam : 𝔱 →ₗ[ℝ] ℂ) (Θ : R.zeroGroup → ℂ),
      R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ →
      R.IsAnalyticallyIntegral 𝔱 (lam - RealReductiveGroup.rho (R.positiveRootsOfForm 𝔱 lam))

end Langlands.RealReductive
