import Langlands.Global.AdelicEisensteinContinuationProof
import Langlands.Global.AdelicEisensteinUnitaryExponentProof
import Langlands.Global.AdelicTopSquareIntegrableSiegelDecayProof

/-! # Norm-one pairing regularity for proper Eisenstein orthogonality

The pairing regularity statement `ProperEisensteinPairingRegularityStatement` follows from
the reduction `properEisensteinPairingRegularity_of_continuation` together with the
meromorphic continuation theorem `eisensteinMeromorphicContinuation` and the unitary
exponent theorem `eisensteinUnitaryExponent`.
-/

set_option autoImplicit false

namespace Langlands.Global

/-- **Norm-one pairing regularity**, used in the proof of Delorme 2023, (4.6). For a proper
standard parabolic, the Eisenstein family on the relative imaginary axis
and a full-group square-integrable test have smooth rational representatives whose paired
enveloping translates are integrable on the norm-one quotient and whose scalar pairing is
continuous in relative imaginary coordinates. -/
theorem properEisensteinPairingRegularity : ProperEisensteinPairingRegularityStatement :=
  properEisensteinPairingRegularity_of_continuation eisensteinMeromorphicContinuation
    eisensteinUnitaryExponent

end Langlands.Global
