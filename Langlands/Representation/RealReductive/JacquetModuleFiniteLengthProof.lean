import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismProof
import Langlands.Algebra.HarishChandra.InvariantEvaluation
import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientProof
import Langlands.Representation.RealReductive.JacquetModuleFiniteLengthReductionProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- In inner type the contravariant Jacquet module of a finitely generated admissible
module for a minimal parabolic pair is Lie-stable and has finite length. -/
theorem jacquetModuleFiniteLength : JacquetModuleFiniteLengthStatement.{u, v, w} :=
  jacquetModuleFiniteLengthReduction casselmanNilradicalQuotient
    Langlands.Algebra.HarishChandra.splitCartanOfReductive
    Langlands.Algebra.HarishChandra.harishChandraIsomorphism
    Langlands.Algebra.HarishChandra.rootReflectionGroupFinite
    Langlands.Algebra.invariantEvaluation

end Langlands.RealReductive
