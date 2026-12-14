import Langlands.Geometry.EtaleSmoothProperPurityReduction
import Langlands.Geometry.CoefficientPresentationExistence
import Langlands.Geometry.SmoothLisseWeilSheafPurity
import Langlands.Geometry.LambdaAdicComparisonProof
import Langlands.Geometry.LambdaAdicWeilSheafPurity
import Langlands.Geometry.LambdaAdicWeilSheafProof
import Langlands.Geometry.PureEigenvalueWeilNumber
import Langlands.Geometry.LambdaAdicWeilSheafFibreIndependence

/-!
# Smooth proper purity for lisse reduction systems

The λ-adic comparison and the associated Weil sheaf identify the Frobenius
operators needed to deduce Deligne's *Weil II*, Corollary 3.3.6, in the
inverse-limit formulation of `SmoothProperLisseSystemPurityStatement`.
-/

namespace Langlands.Geometry.EtaleSmoothProperPurity

open Langlands.Geometry.LambdaAdicWeilSheaf Langlands.Geometry.LambdaAdicRealization

universe u wX wR

/-- For a pointwise pure lisse reduction system of weight `w` on a smooth proper
scheme over `k`, the eigenvalues of the `j`-th Frobenius power in degree `i`
are Weil numbers of weight `i + w` for `|k| ^ j` whenever `j > 0`. -/
theorem smoothProperLisseSystemPurity :
    SmoothProperLisseSystemPurityStatement.{u, wX, wR} :=
  smoothProperPurityReduction lambdaAdicComparison lambdaAdicWeilSheaf
    LambdaAdicWeilSheafFibreIndependence.geometricFibreIndependence
    pointwisePurityTransport pureEigenvalueWeilNumber coefficientPresentationExistence
    smoothLisseWeilSheafPurity

end Langlands.Geometry.EtaleSmoothProperPurity
