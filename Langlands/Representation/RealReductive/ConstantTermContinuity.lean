import Langlands.Representation.RealReductive.ConjugationAverageSchwartz
import Langlands.Representation.RealReductive.ConstantTermContinuityReduction
import Langlands.Representation.RealReductive.ConstantTermXiEstimate

/-!
# Schwartz continuity of the constant term of the conjugation average

The reduction uses the Schwartz bounds for conjugation averaging and the
normalized spherical integral estimate along the nilradical.
-/

namespace Langlands.RealReductive

universe u v

/-- The constant term of the `K`-average has Schwartz derivative slices on the
Levi with uniform rapid decay in the split variable (Wallach, 7.2.1 and 7.4.4). -/
theorem constantTermContinuity : ConstantTermContinuityStatement.{u, v} :=
  constantTermContinuityReduction.{u, v} conjugationAverageSchwartz.{u, v}
    constantTermXiEstimate.{u, v}

end Langlands.RealReductive
