import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientStatement
import Langlands.Representation.RealReductive.CentralCharacterAdmissibilityStatement
import Langlands.Representation.RealReductive.MinimalPrincipalSeriesFrobeniusStatement

/-! # The algebraic subrepresentation theorem from its inputs -/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w w'

/-- The algebraic subrepresentation theorem for a minimal parabolic follows from the finite
nonzero nilradical quotient, admissibility from a central character, and Frobenius reciprocity
for a minimal principal series. -/
def AlgebraicMinimalPrincipalSeriesSubrepresentationReductionStatement : Prop :=
  CasselmanNilradicalQuotientStatement.{u, v, w} →
    CentralCharacterAdmissibilityStatement.{u, v, w} →
    MinimalPrincipalSeriesFrobeniusStatement.{u, v, w, w'} →
    AlgebraicMinimalPrincipalSeriesSubrepresentationStatement.{u, v, w, w'}

end Langlands.RealReductive
