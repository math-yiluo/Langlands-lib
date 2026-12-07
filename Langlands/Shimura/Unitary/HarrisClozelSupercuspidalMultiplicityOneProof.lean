import Langlands.Shimura.Unitary.HarrisClozelSupercuspidalCorollariesProof
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalGlobalTransferReductionProof
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessReductionProof
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof
import Langlands.JacquetLanglands.CharZeroProof

/-! # Multiplicity one for the Harris–Clozel summand

`harrisClozelSupercuspidalMultiplicityOne` proves
`HarrisClozelSupercuspidalMultiplicityOneStatement` as the second conclusion of
`harrisClozelSupercuspidalCorollaries`, applied to the transfer from `GL_{r+1}` and to
multiplicity one for central division algebras with two division places, each obtained from its
reduction with `DivisionHeckeClass.divisionOutsideComponentsPlaceLevel`,
`JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` and
`JacquetLanglands.jacquetLanglandsCharZero`. See the paired Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Multiplicity one for the Harris–Clozel summand.** For the Harris division datum over a CM
field, division at a finite place `v` and at its conjugate and split at every other finite place,
and a cuspidal presentation of `GL_{r+1}` supercuspidal at `v`: a closed irreducible summand of the
canonical quotient `L²` of the unit group with a finite constituent at `v` that is a division local
transfer of the component at `v` equals every closed irreducible summand isometrically equivalent
to it. -/
theorem harrisClozelSupercuspidalMultiplicityOne :
    HarrisClozelSupercuspidalMultiplicityOneStatement :=
  (harrisClozelSupercuspidalCorollaries
    (divisionAlgebraSupercuspidalGlobalTransferReduction
      Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel
      Langlands.JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0})
    (divisionAlgebraSupercuspidalUniquenessReduction
      Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel
      Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace.{0, 0, 0}
      Langlands.JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}).1).2

end Langlands.Shimura.HarrisClozel
