import Langlands.Algebra.HarishChandra.HarishChandraIsomorphismProof
import Langlands.Algebra.HarishChandra.InvariantEvaluation
import Langlands.Algebra.HarishChandra.RootReflectionGroupFiniteProof
import Langlands.Algebra.HarishChandra.SplitCartanOfReductive
import Langlands.Representation.RealReductive.InducedInfinitesimalCharacterReduction
import Langlands.Representation.RealReductive.NormalizedInductionSmoothComparisonProof
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-!
# The infinitesimal character of normalized induction
-/

namespace Langlands.RealReductive

universe u v w

open Langlands.Algebra Langlands.Algebra.HarishChandra

/-- For an inner-type real reductive group, normalized induction adds
the split exponent to the inducing Harish-Chandra parameter, with the
absolute Weyl orbit criterion and the finite exponent bound. -/
theorem inducedInfinitesimalCharacter :
    InducedInfinitesimalCharacterStatement.{u, v, w} :=
  inducedInfinitesimalCharacterReduction zeroLeviLieAlgebra
    normalizedInductionSmoothComparison splitCartanOfReductive
    rootReflectionGroupFinite harishChandraIsomorphism invariantEvaluation

end Langlands.RealReductive
