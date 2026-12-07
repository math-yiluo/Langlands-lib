import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferReductionProof
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof
import Langlands.JacquetLanglands.CharZeroProof

/-! # Transfer from `GL_{r+1}` to a central division algebra

`divisionAlgebraSupercuspidalTwoPlaceGlobalTransfer` proves
`DivisionAlgebraSupercuspidalGlobalTransferStatement` by discharging the two premises of
`divisionAlgebraSupercuspidalGlobalTransferReduction` with
`DivisionHeckeClass.divisionOutsideComponentsPlaceLevel` and
`JacquetLanglands.jacquetLanglandsCharZero`. See the paired Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Transfer from `GL_{r+1}` to a central division algebra.** For a central division algebra
of dimension `(r + 1)²` over a number field, division at the distinct finite places `v₀`, `v₁` and
split at every other place, every presentation of the source class of a cuspidal realization of
`GL_{r+1}` with unitary central character and a band unitary form (supercuspidal at `v₀`,
square-integrable at `v₁`) has a closed irreducible summand of the canonical quotient `L²` of the
unit group in the global transfer relation with it. -/
theorem divisionAlgebraSupercuspidalTwoPlaceGlobalTransfer :
    DivisionAlgebraSupercuspidalGlobalTransferStatement :=
  divisionAlgebraSupercuspidalGlobalTransferReduction
    Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel
    Langlands.JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}

end Langlands.Shimura.HarrisClozel
