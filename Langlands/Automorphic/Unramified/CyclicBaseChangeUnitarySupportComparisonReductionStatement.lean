import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonStatement
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportStatement
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement

/-! # Two implications concluding the cyclic base change comparison for unitary supports

The conclusion of both implications is `CyclicBaseChangeUnitarySupportComparisonStatement`:
clause N′ of the strong cyclic support statement, in lattice form, for local supports of
unitary classes. The first derives it, with the number fields in `Type`, from the cuspidal
cyclic lift with two split supercuspidal places and the comparison of local supports under
isobaric weak base change. The second derives it from the strong cyclic support statement
(the support form of Arthur–Clozel 1989, Chapter III, Theorem 5.1). Proposition definitions
only; see the paired Markdown.
-/

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.IsobaricData

/-- **Unitary support comparison from the cuspidal lift.** The cuspidal cyclic lift with two
split supercuspidal places (`CuspidalCyclicBaseChangeLiftAnyDegreeStatement`, with both
number fields and both spectral presentations in universe `0`) and the comparison of local
supports under isobaric weak base change (`IsobaricWeakBaseChangeLocalSupportStatement`)
imply `CyclicBaseChangeUnitarySupportComparisonStatement` for number fields in `Type`, with
the presentations over both fields in one universe `uP`. -/
def CyclicBaseChangeUnitarySupportComparisonFromLiftStatement : Prop :=
  TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeStatement.{0, 0, 0} →
    Unramified.IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, 0, 0, uP, uP} →
      CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, 0, 0, uP, uP}

/-- **Unitary support comparison from the strong cyclic support statement.** The strong
cyclic support statement `CyclicStrongBaseChangeSupportStatement` implies
`CyclicBaseChangeUnitarySupportComparisonStatement` at the same universe parameters. -/
def CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement : Prop :=
  Unramified.CyclicStrongBaseChangeSupportStatement.{uK, uV, uF, uE, uP, uQ} →
    CyclicBaseChangeUnitarySupportComparisonStatement.{uK, uV, uF, uE, uP, uQ}

end Langlands.Automorphic.IsobaricData
