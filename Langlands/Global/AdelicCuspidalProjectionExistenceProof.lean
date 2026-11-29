import Langlands.Global.AdelicCuspidalProjectionExistenceReduction
import Langlands.Global.AdelicLeviCuspFormMajorantProof
import Langlands.Global.AdelicParabolicCuspidalVanishingProof
import Langlands.Global.AdelicParabolicReproducingKernelProof
import Langlands.Global.AdelicContinuousCuspidalProjectionProof

/-! # Cuspidal projections on parabolic quotients -/

universe u

namespace Langlands.Global

/-- Every automorphic function on a standard parabolic quotient has an automorphic cuspidal
projection characterized by the absolutely convergent norm-one Levi pairings of
Bernstein–Lapid (6.8). -/
theorem cuspidalProjectionExistence : CuspidalProjectionExistenceStatement.{u} :=
  cuspidalProjectionExistenceReduction leviCuspFormPairingMajorant parabolicCuspidalVanishing
    parabolicReproducingKernel continuousCuspidalProjectionExistence

end Langlands.Global
