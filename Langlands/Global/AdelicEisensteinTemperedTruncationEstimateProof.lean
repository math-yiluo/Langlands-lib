import Langlands.Global.AdelicEisensteinTruncationSourceAssembly
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

/-! # The characteristic-to-regularized truncation estimate (Delorme 2023, Theorem 7.1)

`eisensteinTemperedTruncationEstimate_of_uniformAsymptotics` derives the estimate from
`LocalTruncatedEisensteinFamilyUniformAsymptoticsStatement`, and
`localTruncatedEisensteinFamilyUniformAsymptotics` proves that statement. -/

set_option autoImplicit false

namespace Langlands.Global

/-- Delorme, *On the spectral theorem of Langlands* (2023), Theorem 7.1, in the Library's
formulation `EisensteinTemperedTruncationEstimateStatement`: the characteristic truncated pairing
of a continued Eisenstein series of square-integrable data with a logarithmically
square-integrable automorphic form differs from the regularized pairing by an exponentially
decreasing error in the truncation parameter, with a polynomial factor in the central
translate. -/
theorem eisensteinTemperedTruncationEstimate : EisensteinTemperedTruncationEstimateStatement :=
  eisensteinTemperedTruncationEstimate_of_uniformAsymptotics
    localTruncatedEisensteinFamilyUniformAsymptotics

end Langlands.Global
