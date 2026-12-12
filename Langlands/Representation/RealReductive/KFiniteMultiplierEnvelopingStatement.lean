import Langlands.Representation.RealReductive.KFiniteDistributionAlgebra

/-! # Multipliers and enveloping derivatives of compact densities -/

namespace Langlands.RealReductive

universe u v

set_option autoImplicit false

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A linear regularization respecting left convolution by compact-finite distributions
also respects left convolution by an enveloping operator on each compact-finite density. -/
def KFiniteMultiplierEnvelopingStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ M : R.kFiniteDistributionAlgebra →ₗ[ℂ] R.biKFiniteTestFunctions,
    (∀ a b : R.kFiniteDistributionAlgebra,
      (M (b * a) : G → ℂ) = R.leftConvolution b (M a)) →
  ∀ h : G → ℂ, R.IsKFiniteDensity h →
  ∀ (U : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) (a b : R.kFiniteDistributionAlgebra),
    a.val = R.densityOperator h →
    b.val = R.envelopingTestAction U * a.val →
    (M b : G → ℂ) = R.leftConvolution (R.envelopingTestAction U) (M a)

end Langlands.RealReductive
