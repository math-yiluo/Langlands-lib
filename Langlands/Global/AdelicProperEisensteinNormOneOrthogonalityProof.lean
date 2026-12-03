import Langlands.Global.AdelicProperEisensteinNormOneOrthogonalityReduction
import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinUniformTemperednessReduction
import Langlands.Global.AdelicUniformTemperednessCriterionProof
import Langlands.Global.AdelicHalfModulusRootProductProof
import Langlands.Global.AdelicEisensteinUnitaryGrowthProof
import Langlands.Global.AdelicEisensteinUnitaryExponentProof
import Langlands.Global.AdelicSquareIntegrableInducedLeviSchwartzProof

/-! # Proper-parabolic Eisenstein orthogonality on the norm-one quotient -/

namespace Langlands.Global

/-- The continued Eisenstein series from a proper parabolic pairs absolutely and to zero
with a square-integrable test on the norm-one quotient at every split-central translate. -/
theorem properEisensteinNormOneOrthogonality : ProperEisensteinNormOneOrthogonalityStatement :=
  properEisensteinNormOneOrthogonalityReduction
    eisensteinMeromorphicContinuation.{0}
    (eisensteinUniformTemperedness_of_criterion
      (uniformTemperednessCriterion_of_halfModulusRootProduct halfModulusRootProduct.{0})
      eisensteinUnitaryUniformGrowth eisensteinUnitaryExponent)
    squareIntegrableInducedFormLeviSchwartz

end Langlands.Global
