import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferStatement
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement
import Langlands.JacquetLanglands.Statements

/-! # Transfer to `GL_{r+1}` of the supercuspidal division class, from three inputs

The implication: the level bound for the outside components of division summands
(`DivisionOutsideComponentsPlaceLevelStatement`), the trace relation on matching cutoff
coefficients of a supercuspidal Jacquet–Langlands pair
(`SupercuspidalCoefficientDivisionMatchingTraceStatement`) and the local Jacquet–Langlands
correspondence (`JacquetLanglandsCharZeroStatement`) give the transfer to `GL_{r+1}` of every
closed irreducible summand of the supercuspidal division class
(`DivisionAlgebraSupercuspidalInverseTransferStatement`). The module states the implication and
contains no proof. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Transfer to `GL_{r+1}` of the supercuspidal division class, from three inputs.**
`DivisionOutsideComponentsPlaceLevelStatement`,
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`
imply `DivisionAlgebraSupercuspidalInverseTransferStatement`. -/
def DivisionAlgebraSupercuspidalInverseTransferReductionStatement : Prop :=
  Langlands.Automorphic.DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement →
    Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0} →
      Langlands.JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0} →
        DivisionAlgebraSupercuspidalInverseTransferStatement

end Langlands.Shimura.HarrisClozel
