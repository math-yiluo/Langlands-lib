import Langlands.GroupScheme.Rational.TypeE8QuasiSplitProof
import Langlands.GroupScheme.Rational.NumberFieldTotallyComplexQuasiSplitTypeE8Proof

/-! # Groups of type `E₈` over totally complex number fields

Over a totally complex number field, a simply connected absolutely almost-simple group of
type `E₈` is quasi-split and has trivial cocycles on finite Galois field covers
(`NumberFieldTotallyComplexTypeE8Statement`). This is the totally complex case of the
Hasse principle in type `E₈` (Platonov–Rapinchuk, §6.8 and Proposition 6.16(A)).

The theorem `numberFieldTotallyComplexTypeE8` applies the reduction
`numberFieldTotallyComplexTypeE8_of_quasiSplit` to the quasi-splitness criterion
`typeE8QuasiSplitOfQuasiSplitCohomology` and to Chernousov's vanishing theorem
`numberFieldTotallyComplexQuasiSplitTypeE8`. -/

universe u

namespace Langlands.GroupScheme

/-- **Groups of type `E₈` over totally complex number fields.** Over a totally complex number
field, a simply connected absolutely almost-simple group of type `E₈` is quasi-split, and
every cocycle of it on a finite Galois field cover is trivial. -/
theorem numberFieldTotallyComplexTypeE8 : NumberFieldTotallyComplexTypeE8Statement.{u} :=
  numberFieldTotallyComplexTypeE8_of_quasiSplit typeE8QuasiSplitOfQuasiSplitCohomology
    numberFieldTotallyComplexQuasiSplitTypeE8

end Langlands.GroupScheme
