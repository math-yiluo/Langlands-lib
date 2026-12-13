import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientReductionProof
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof
import Langlands.Representation.RealReductive.AlgebraicSubquotientTheoremProof
import Langlands.Representation.RealReductive.SubquotientGlobalizationProof
import Langlands.Representation.RealReductive.ChamberExpansionVanishingProof
import Langlands.Representation.RealReductive.CoefficientAsymptoticsProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- In inner type the nilradical coinvariants of a nonzero finitely generated admissible
module for a minimal parabolic pair are finite-dimensional and nonzero. -/
theorem casselmanNilradicalQuotient : CasselmanNilradicalQuotientStatement.{u, v, w} :=
  casselmanNilradicalQuotientReduction osborneFiniteGeneration algebraicSubquotientTheorem
    subquotientGlobalization chamberExpansionVanishing coefficientAsymptotics

end Langlands.RealReductive
