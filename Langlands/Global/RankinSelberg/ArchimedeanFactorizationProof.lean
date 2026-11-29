import Langlands.Global.RankinSelberg.ArchimedeanFactorizationOrdinaryReduction
import Langlands.Global.RankinSelberg.ArchimedeanOrdinaryTestsFromGeneration
import Langlands.Global.RankinSelberg.ComplexOrdinaryNormalizedGenerationProof
import Langlands.Global.RankinSelberg.ComplexUnequalOrdinaryPlaceTestsProof
import Langlands.Global.RankinSelberg.EqualSemilocalEquationTCFromOrdinaryTests
import Langlands.Global.RankinSelberg.InfiniteWhittakerSliceProof
import Langlands.Global.RankinSelberg.RealEqualOrdinaryPlaceTestsProof
import Langlands.Global.RankinSelberg.RealPlaceFunctionalEquationProof
import Langlands.Global.RankinSelberg.RealUnequalOrdinaryPlaceTestsProof

/-! # Archimedean factorization of the partial Rankin–Selberg integrals -/

universe u uQ

namespace Langlands.Global.RankinSelbergGlobal

/-- The ordinary archimedean tests and the local functional equations give the partial
Rankin–Selberg factorizations in both rank ranges. -/
theorem archimedeanFactorization : ArchimedeanFactorizationStatement.{u, uQ} :=
  archimedeanFactorizationOrdinaryReduction infiniteWhittakerSliceModel
    realPlaceFunctionalEquation realUnequalOrdinaryPlaceTests complexUnequalOrdinaryPlaceTests
    realEqualOrdinaryPlaceTestsPositiveRank
    (complexOrdinaryPlaceTests_of_generation complexOrdinaryNormalizedGeneration
      complexWhittakerRestrictionOnto).2

end Langlands.Global.RankinSelbergGlobal
