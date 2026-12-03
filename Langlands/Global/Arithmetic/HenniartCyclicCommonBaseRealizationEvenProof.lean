import Langlands.Global.Arithmetic.HenniartCyclicCommonBaseRealizationAuxiliaryProof

/-! # Simultaneous CM common base realization of even real degree -/

set_option autoImplicit false

universe uK

namespace Langlands.Global

/-- One rational CM Galois model gives compatible common bases and paired-place
configurations for both fields of a cyclic local step, the lower base of even real
degree. -/
theorem henniartCyclicCommonBaseRealizationEven :
    HenniartCyclicCommonBaseRealizationEvenStatement.{uK} :=
  henniartCyclicCommonBaseRealizationEvenStatement_of_auxiliary
    henniartCyclicCommonBaseRealizationAuxiliary

end Langlands.Global
