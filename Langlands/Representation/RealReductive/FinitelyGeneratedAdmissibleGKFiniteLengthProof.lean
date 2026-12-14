import Langlands.Representation.RealReductive.CasselmanNilradicalQuotientProof
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.JacquetModuleExactnessProof
import Langlands.Representation.RealReductive.JacquetModuleFiniteLengthProof
import Langlands.Representation.RealReductive.MinimalParabolicPairExistenceProof
import Langlands.Representation.RealReductive.OsborneFiniteGenerationProof

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

/-- In inner type every finitely generated admissible `(𝔤_ℂ, K)`-module has finite length. -/
theorem finitelyGeneratedAdmissibleGKFiniteLength :
    FinitelyGeneratedAdmissibleGKFiniteLengthStatement.{u, v, w} :=
  finitelyGeneratedAdmissibleGKFiniteLengthReduction minimalParabolicPairExistence
    casselmanNilradicalQuotient osborneFiniteGeneration jacquetModuleExactness
    jacquetModuleFiniteLength

end Langlands.RealReductive
