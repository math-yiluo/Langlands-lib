import Langlands.Representation.RealReductive.Instances.Unitary
import Langlands.Representation.RealReductive.SplitRankOne

/-!
# The split-rank bound for unitary groups

The unitary group of a Hermitian form has split rank at most one when the
positive or negative index is at most one.
-/

set_option autoImplicit false

namespace Langlands.RealReductive

/-- In `unitaryGroup n p` either `p ≤ 1` or `n ≤ p + 1` suffices for split rank at most one. -/
def UnitarySplitRankOneStatement : Prop :=
  ∀ n p : ℕ, (p ≤ 1 ∨ n ≤ p + 1) → (unitaryGroup n p).HasSplitRankAtMostOne

end Langlands.RealReductive
