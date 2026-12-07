import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalUniquenessReductionProof
import Langlands.Automorphic.DivisionOutsideComponentsPlaceLevelProof
import Langlands.JacquetLanglands.SupercuspidalCoefficientDivisionMatchingTraceProof
import Langlands.JacquetLanglands.CharZeroProof

/-! # Rigidity of the supercuspidal division class

`divisionAlgebraSupercuspidalRigidity` proves `DivisionAlgebraSupercuspidalRigidityStatement` as
the second conclusion of `divisionAlgebraSupercuspidalUniquenessReduction`, whose three premises
are discharged with `DivisionHeckeClass.divisionOutsideComponentsPlaceLevel`,
`JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace` and
`JacquetLanglands.jacquetLanglandsCharZero`. See the paired Markdown. -/

namespace Langlands.Shimura.HarrisClozel

/-- **Rigidity of the supercuspidal division class.** For a central division algebra of dimension
`(r + 1)²` over a number field, division at the distinct finite places `v₀`, `v₁` and split at
every other place, two closed irreducible summands of the canonical quotient `L²` of the unit group,
each with a component at `v₀` that is the local Jacquet–Langlands partner of a supercuspidal
representation, are equal if they have a common irreducible admissible constituent at every finite
place outside a finite set. -/
theorem divisionAlgebraSupercuspidalRigidity : DivisionAlgebraSupercuspidalRigidityStatement :=
  (divisionAlgebraSupercuspidalUniquenessReduction
    Langlands.Automorphic.DivisionHeckeClass.divisionOutsideComponentsPlaceLevel
    Langlands.JacquetLanglands.supercuspidalCoefficientDivisionMatchingTrace.{0, 0, 0}
    Langlands.JacquetLanglands.jacquetLanglandsCharZero.{0, 0, 0}).2

end Langlands.Shimura.HarrisClozel
