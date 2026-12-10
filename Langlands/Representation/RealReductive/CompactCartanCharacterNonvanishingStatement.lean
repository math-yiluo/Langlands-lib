import Langlands.Representation.RealReductive.CompactCartanExponentialStatement
import Langlands.Representation.RealReductive.DiscreteSeriesParameter

/-! # Nonvanishing of the discrete series character on its compact Cartan -/

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G]

/-- For a regular parameter, the compact Cartan character formula takes a nonzero
value at a regular point, given exponential surjectivity on compact Cartans. -/
def CompactCartanCharacterNonvanishingStatement (R : RealReductiveGroup A G) : Prop :=
  CompactCartanExponentialStatement R →
    ∀ (𝔱 : LieSubalgebra ℝ R.lieAlgebra), R.IsCompactCartan 𝔱 →
      ∀ lam : 𝔱 →ₗ[ℝ] ℂ, R.IsRegularParameter 𝔱 lam →
        ∀ Θ : R.zeroGroup → ℂ, R.IsDiscreteSeriesCharacterFormula 𝔱 lam Θ →
          ∃ g : R.zeroGroup, (g : G) ∈ R.compactCartanSubgroup 𝔱 ∧
            R.IsRegular (g : G) ∧ Θ g ≠ 0

end Langlands.RealReductive
