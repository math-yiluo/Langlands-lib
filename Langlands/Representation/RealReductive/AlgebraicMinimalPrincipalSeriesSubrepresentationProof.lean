import Langlands.Representation.RealReductive.AlgebraicMinimalPrincipalSeriesSubrepresentationReductionProof
import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientProof
import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityProof
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFrobeniusProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

/-- Casselman's subrepresentation theorem in inner type, for a fixed minimal parabolic pair
and an irreducible algebraic module with a specified infinitesimal character. -/
theorem algebraicMinimalPrincipalSeriesSubrepresentation :
    AlgebraicMinimalPrincipalSeriesSubrepresentationStatement.{u, v, w, w'} :=
  algebraicMinimalPrincipalSeriesSubrepresentationReduction casselmanNilradicalQuotient
    centralCharacterAdmissibility minimalPrincipalSeriesFrobenius

end Langlands.RealReductive
