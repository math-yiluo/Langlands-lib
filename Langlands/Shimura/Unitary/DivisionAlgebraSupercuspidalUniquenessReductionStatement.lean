import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalMultiplicityOneStatement
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalRigidityStatement
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelStatement
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement
import Langlands.JacquetLanglands.Statements

/-! # Multiplicity one and rigidity in the supercuspidal division class, from three inputs

The implication: the level bound for the outside components of division summands
(`DivisionOutsideComponentsPlaceLevelStatement`), the trace relation on matching cutoff
coefficients of a supercuspidal Jacquet–Langlands pair
(`SupercuspidalCoefficientDivisionMatchingTraceStatement`) and the local Jacquet–Langlands
correspondence (`JacquetLanglandsCharZeroStatement`) give multiplicity one and rigidity for the
supercuspidal division class. The module states the implication and contains no proof. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Multiplicity one and rigidity for the supercuspidal division class, from three inputs.**
`DivisionOutsideComponentsPlaceLevelStatement`,
`SupercuspidalCoefficientDivisionMatchingTraceStatement` and `JacquetLanglandsCharZeroStatement`
imply `DivisionAlgebraSupercuspidalMultiplicityOneStatement` and
`DivisionAlgebraSupercuspidalRigidityStatement`. -/
def DivisionAlgebraSupercuspidalUniquenessReductionStatement : Prop :=
  Langlands.Automorphic.DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement →
    Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0} →
      Langlands.JacquetLanglands.JacquetLanglandsCharZeroStatement.{0, 0, 0} →
        DivisionAlgebraSupercuspidalMultiplicityOneStatement ∧
          DivisionAlgebraSupercuspidalRigidityStatement

end Langlands.Shimura.HarrisClozel
