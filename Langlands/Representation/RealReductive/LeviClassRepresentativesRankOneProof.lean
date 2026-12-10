import Langlands.Representation.RealReductive.LeviClassRepresentativesRankOneStatement
import Langlands.Representation.RealReductive.LeviClassRepresentativesProof

/-!
# Finitely many Levi classes in a regular conjugacy class, split rank at most one: proof

`leviClassRepresentativesRankOne R` proves `LeviClassRepresentativesRankOneStatement R`. The
general theorem `leviClassRepresentatives R` (module `LeviClassRepresentativesProof`) proves
`LeviClassRepresentativesStatement R` for every `R`, without a bound on the split rank, so the
hypothesis `R.HasSplitRankAtMostOne` is not used.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- **Finitely many `MA`-classes in a regular `⁰G`-class, split rank at most one**
(`LeviClassRepresentativesRankOneStatement`), a special case of `leviClassRepresentatives`. -/
theorem leviClassRepresentativesRankOne (R : RealReductiveGroup 𝔸 G) :
    LeviClassRepresentativesRankOneStatement.{u, v} R :=
  fun _ => leviClassRepresentatives R

end Langlands.RealReductive
