import Langlands.Representation.RealReductive.CasimirMultiplier

/-! # Small Cartan tubes around the maximal compact subgroup -/

noncomputable section

namespace Langlands.RealReductive

set_option autoImplicit false

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every neighbourhood of the maximal compact subgroup contains the Cartan tubes
of sufficiently small absolute radius. -/
def CartanTubeNeighborhoodStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ (B : R.CasimirForm) (W : Set G), W ∈ nhdsSet (R.maximalCompact : Set G) →
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℝ, |r| < ε → R.cartanTube B r ⊆ W

end Langlands.RealReductive
