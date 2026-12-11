import Langlands.Algebra.HarishChandra.ChevalleyRestriction
import Langlands.Algebra.HarishChandra.HarishChandraSurjectivity

/-!
# The Harish-Chandra isomorphism for a complex reductive Lie algebra
-/

namespace Langlands.Algebra.HarishChandra

universe v

/-- Homogeneous Chevalley restriction yields the Harish-Chandra
isomorphism with its Verma congruence. -/
theorem harishChandraIsomorphism : HarishChandraIsomorphismStatement.{v} :=
  harishChandraIsomorphism_of_chevalley chevalleyRestriction

end Langlands.Algebra.HarishChandra
