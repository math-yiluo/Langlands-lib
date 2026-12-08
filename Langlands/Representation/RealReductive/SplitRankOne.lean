import Langlands.Representation.RealReductive.Cartan

/-!
# Linear real reductive groups of split rank at most one

The split rank of every θ-stable Cartan is at most one, with the central split Lie
algebra removed as in `RealReductiveGroup.splitRank`. This bound is the restriction
used in the rank-one forms of the separation of orbital integrals by tempered
characters.
-/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every θ-stable Cartan subalgebra has split rank at most one modulo the central split
component. -/
def HasSplitRankAtMostOne (R : RealReductiveGroup 𝔸 G) : Prop :=
  ∀ 𝔥 : LieSubalgebra ℝ R.lieAlgebra,
    R.IsCartanSubalgebra 𝔥 → R.IsThetaStableCartan 𝔥 → R.splitRank 𝔥 ≤ 1

end Langlands.RealReductive.RealReductiveGroup
