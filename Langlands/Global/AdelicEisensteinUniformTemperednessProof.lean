import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinUniformTemperednessReduction
import Langlands.Global.AdelicEisensteinUnitaryExponentProof
import Langlands.Global.AdelicEisensteinUnitaryGrowthReduction
import Langlands.Global.AdelicHalfModulusRootProductProof
import Langlands.Global.AdelicUniformTemperednessCriterionProof

/-! # Uniform temperedness of Eisenstein series on compact sets of unitary parameters -/

namespace Langlands.Global

/-- Delorme 2023, Proposition 4.1, for the Eisenstein series itself in the Siegel-set
form of `EisensteinUniformTemperednessStatement`. -/
theorem eisensteinUniformTemperedness : EisensteinUniformTemperednessStatement :=
  eisensteinUniformTemperedness_of_criterion
    (uniformTemperednessCriterion_of_halfModulusRootProduct halfModulusRootProduct)
    (eisensteinUnitaryUniformGrowthReduction eisensteinMeromorphicContinuation)
    eisensteinUnitaryExponent

end Langlands.Global
