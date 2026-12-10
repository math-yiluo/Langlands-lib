import Langlands.Representation.RealReductive.LeviGroup
import Langlands.Representation.RealReductive.SplitComponent

/-!
# The group `⁰M` of the zero Levi

The zero-Levi factor `M = ⁰Z_G(A)` of a parabolic pair is its own zero group. The
statement uses the zero group defined by continuous real characters.
-/

namespace Langlands.RealReductive

universe u v

/-- Every continuous real multiplicative character of the zero Levi takes values
whose squares are one. -/
def ZeroLeviZeroGroupStatement : Prop :=
  ∀ (𝔸 : Type u) [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
    [IsModuleTopology ℝ 𝔸] (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G) (P : ParabolicPair R),
    P.zeroLevi.zeroGroup = ⊤

end Langlands.RealReductive
