import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferStatement
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement
import Langlands.JacquetLanglands.Statements

/-! # Transfer from `GL_{r+1}` to a central division algebra, from two inputs

The implication: the level bound for the outside components of division summands
(`DivisionOutsideComponentsPlaceLevelStatement`) and the local Jacquet–Langlands correspondence
(`JacquetLanglandsCharZeroStatement`) give the transfer of every cuspidal realization of the
supercuspidal source class to the unit group of a central division algebra with two division
places (`DivisionAlgebraSupercuspidalGlobalTransferStatement`). The module states the
implication and contains no proof. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Transfer from `GL_{r+1}` to a central division algebra, from two inputs.**
`DivisionOutsideComponentsPlaceLevelStatement` and `JacquetLanglandsCharZeroStatement` imply
`DivisionAlgebraSupercuspidalGlobalTransferStatement`. -/
def DivisionAlgebraSupercuspidalGlobalTransferReductionStatement : Prop :=
  Langlands.Automorphic.DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement →
    Langlands.JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0} →
      DivisionAlgebraSupercuspidalGlobalTransferStatement

end Langlands.Shimura.HarrisClozel
