import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # A convolution left unit for a compact-finite density -/

namespace Langlands.RealReductive

universe u v

set_option autoImplicit false

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Each compact-finite density has a left unit given by another compact-finite density,
with convolution expressed by composition of operators on the test functions. -/
def KFiniteDensityLeftUnitStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ h : G → ℂ, R.IsKFiniteDensity h →
    ∃ p : G → ℂ, R.IsKFiniteDensity p ∧
      R.densityOperator p * R.densityOperator h = R.densityOperator h

end Langlands.RealReductive
