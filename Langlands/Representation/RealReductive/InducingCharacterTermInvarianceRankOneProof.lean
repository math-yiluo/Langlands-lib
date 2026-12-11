import Langlands.Representation.RealReductive.InducingCharacterTermInvarianceProof
import Langlands.Representation.RealReductive.InducingCharacterTermInvarianceRankOneStatement

/-!
# The inducing character term is a class function on `MA`, split rank at most one

This module proves `InducingCharacterTermInvarianceRankOneStatement` as a corollary of
`inducingCharacterTermInvariance`, which proves `InducingCharacterTermInvarianceStatement` for
every real reductive group; the hypothesis `R.HasSplitRankAtMostOne` is not used.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **The inducing character term is a class function on `MA`, split rank at most one.** -/
theorem inducingCharacterTermInvarianceRankOne (R : RealReductiveGroup 𝔸 G) :
    InducingCharacterTermInvarianceRankOneStatement.{u, v, w} R :=
  fun _ => inducingCharacterTermInvariance.{u, v, w} R

end Langlands.RealReductive
