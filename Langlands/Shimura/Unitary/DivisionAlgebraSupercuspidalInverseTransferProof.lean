import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferReductionProof
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof
import Langlands.JacquetLanglands.CharZeroProof

/-! # Transfer to `GL_{r+1}` of the supercuspidal division class

`divisionAlgebraSupercuspidalInverseTransfer` proves
`DivisionAlgebraSupercuspidalInverseTransferStatement` by discharging the three premises of
`divisionAlgebraSupercuspidalInverseTransferReduction` with
`DivisionHeckeClass.divisionOutsideComponentsPlaceLevel`,
`JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` and
`JacquetLanglands.jacquetLanglandsCharZero`. See the paired Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Transfer to `GL_{r+1}` of the supercuspidal division class.** For a central division
algebra of dimension `(r + 1)²` over a number field, division at the distinct finite places `v₀`,
`v₁` and split at every other place, every closed irreducible summand of the canonical quotient
`L²` of the unit group whose component at `v₀` is the local Jacquet–Langlands partner of a
supercuspidal representation is in the global transfer relation with a presentation of the source
class of a cuspidal realization of `GL_{r+1}` with unitary central character and a band unitary
form. -/
theorem divisionAlgebraSupercuspidalInverseTransfer :
    DivisionAlgebraSupercuspidalInverseTransferStatement :=
  divisionAlgebraSupercuspidalInverseTransferReduction
    Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel
    Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace.{0, 0, 0}
    Langlands.JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}

end Langlands.Shimura.HarrisClozel
