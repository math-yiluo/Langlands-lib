import Langlands.Global.AdelicEisensteinCuspidalTestSystemReduction
import Langlands.Global.AdelicEisensteinStandardizationProof
import Langlands.Global.AdelicEisensteinUniformCuspidalExpansionProof
import Langlands.Global.AdelicEisensteinRegularUniquenessProof
import Langlands.Global.AdelicCuspidalProjectionDecompositionProof
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicParameterTwistAutomorphy

/-! # The cuspidal equations of the characterizing system of Eisenstein series

Proof of `EisensteinCuspidalTestSystemStatement` (Bernstein–Lapid §8.4, the cuspidal
equations (8.2b) and their consequences (8.3), (6.21) and (6.22)): the conditional proof
`eisensteinCuspidalTestSystem_of` applied to the proofs of its six premises. -/

universe u

namespace Langlands.Global

/-- Bernstein–Lapid §8.4: for an Eisenstein series of an automorphic form on a parabolic
quotient of a connected reductive group over a number field, there are a standard family, a
maximal compact Iwasawa subgroup and, in every linear coordinates of the parameter, monic
translation polynomials with nonzero constant coefficient and entire coefficients, such that on
every space `𝔉^R_L` there is an analytic system of scalar linear equations whose solutions have
constant terms sent into the cuspidal annihilators by these polynomials in the left translation.
At regular parameters every vector of `𝔉^R_L` representing the Eisenstein series is a solution,
and every automorphic solution has the Eisenstein series as its underlying function. -/
theorem eisensteinCuspidalTestSystem : EisensteinCuspidalTestSystemStatement.{u} :=
  eisensteinCuspidalTestSystem_of eisensteinStandardization eisensteinUniformCuspidalExpansion
    eisensteinRegularUniqueness cuspidalProjectionDecomposition leviCuspFormPairingMajorant
    parameterTwistAutomorphy

end Langlands.Global
