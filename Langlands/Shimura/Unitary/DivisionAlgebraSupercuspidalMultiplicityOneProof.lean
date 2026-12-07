import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessReductionProof
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof
import Langlands.JacquetLanglands.CharZeroProof

/-! # Multiplicity one in the supercuspidal division class

`divisionAlgebraSupercuspidalMultiplicityOne` proves
`DivisionAlgebraSupercuspidalMultiplicityOneStatement` as the first conclusion of
`divisionAlgebraSupercuspidalUniquenessReduction`, whose three premises are discharged with
`DivisionHeckeClass.divisionOutsideComponentsPlaceLevel`,
`JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` and
`JacquetLanglands.jacquetLanglandsCharZero`. See the paired Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Multiplicity one in the supercuspidal division class.** For a central division algebra of
dimension `(r + 1)²` over a number field, division at the distinct finite places `v₀`, `v₁` and
split at every other place, a closed irreducible summand of the canonical quotient `L²` of the unit
group whose component at `v₀` is the local Jacquet–Langlands partner of a supercuspidal
representation equals every closed irreducible summand isometrically equivalent to it. -/
theorem divisionAlgebraSupercuspidalMultiplicityOne :
    DivisionAlgebraSupercuspidalMultiplicityOneStatement :=
  (divisionAlgebraSupercuspidalUniquenessReduction
    Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel
    Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace.{0, 0, 0}
    Langlands.JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}).1

end Langlands.Shimura.HarrisClozel
