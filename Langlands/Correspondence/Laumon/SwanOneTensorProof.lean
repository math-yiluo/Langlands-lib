import Langlands.Correspondence.Laumon.SwanOneTensorReduction
import Langlands.Correspondence.Laumon.IrreducibleSingleSlopeReduction
import Langlands.Correspondence.Laumon.SlopesProof
import Langlands.Correspondence.Laumon.SlopeIntegralityReduction
import Langlands.Correspondence.Laumon.FiniteInertiaPositiveBreakModelProof
import Langlands.LocalFactor.Ramification.LocalSwanIntegralityProof

/-!
# Proof of Laumon's Proposition (2.1.2.7)

This module proves `SwanOneTensorStatement` of `Langlands.Correspondence.Laumon.SlopeCalculus`
by supplying the three inputs of the reduction `swanOneTensor_of_slopes` with their proofs in
the Library.
-/

namespace Langlands.Henniart.Laumon

/-- **Laumon, Proposition (2.1.2.7)** (pp. 153–154): twisting by a line of Swan conductor one.
The reduction `swanOneTensor_of_slopes` is applied to the exactness of the slope decomposition
(`slopesExact`), to the single slope of an irreducible representation (obtained from
`slopesExact` by `irreducibleSingleSlope_of_slopesExact`), and to the integrality of slopes
(`slopeIntegralityReduction` applied to `slopesExact`, `finiteInertiaPositiveBreakModel` and
`finiteInertiaSwanIntegrality`). -/
theorem swanOneTensor.{u₁, u₂, u₃, u₄} : SwanOneTensorStatement.{u₁, u₂, u₃, u₄} :=
  swanOneTensor_of_slopes slopesExact (irreducibleSingleSlope_of_slopesExact slopesExact)
    (slopeIntegralityReduction slopesExact finiteInertiaPositiveBreakModel
      Langlands.Ramification.Local.finiteInertiaSwanIntegrality)

end Langlands.Henniart.Laumon
