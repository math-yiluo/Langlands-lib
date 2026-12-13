import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetzReduction
import Langlands.Geometry.EtaleFrobeniusCorrespondencePackageProof
import Langlands.Geometry.EtaleFirstLegFrobeniusContractionProof
import Langlands.Geometry.LambdaAdicIntegralPushforwardComparison
import Langlands.Geometry.LisseInverseImageProof
import Langlands.Geometry.LambdaAdicLevelUnits
import Langlands.Geometry.LambdaAdicAmbientBounded
import Langlands.Geometry.LambdaAdicCohomologyNegative
import Langlands.Geometry.LambdaAdicStalkOffZero
import Langlands.Geometry.LambdaAdicCohomologyFinite
import Langlands.Geometry.CohomologyEventuallyZeroProof
import Langlands.Geometry.LambdaAdicCanonicalPullbackProof
import Langlands.Geometry.LambdaAdicCanonicalPullbackCoherenceProof
import Langlands.Geometry.LambdaAdicCanonicalStalkProof
import Langlands.Geometry.LambdaAdicProperPushforwardComparison
import Langlands.Geometry.LambdaAdicRationalPushforwardComparison
import Langlands.Geometry.ProEtaleTorsorTracePullbackProof
import Langlands.Geometry.LambdaAdicCoherentComparisonReductionProof
import Langlands.Geometry.LambdaAdicComparisonReductionProof

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry.ProEtale.CondensedRing LambdaAdicRealization

/-- The λ-adic Lefschetz formula for positive model Frobenius twists. -/
theorem frobeniusCorrespondenceLefschetz :
    FrobeniusCorrespondenceLefschetzStatement.{u, wX, wC, wR} :=
  let hp := properLambdaAdicComparisonReduction rationalPushforwardComparisonStatement
    integralPushforwardComparisonStatement
  let hc := cohomologyPullbackReduction properPushforwardComparisonStatement hp
  let ht := cohomologyComparisonTraceReduction.{u, wX, wC, wR} hc proEtaleTorsorTracePullback
  let hd := coherentComparisonReduction canonicalPullbackIsIso canonicalPullbackCoherent ht
    canonicalStalkComparison
  let h := lambdaAdicComparisonReduction lisseInverseImage levelUnitsIso ambientBounded
    cohomologyNegativeStatement stalkOffZeroStatement cohomologyFiniteDimensionalStatement
    cohomologyEventuallyZero hd
  frobeniusCorrespondenceLefschetz_of_comparison h frobeniusCorrespondencePackage
    etaleFirstLegFrobeniusContracting

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
