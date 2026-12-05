import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonInTypeStatement
import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportProof
import Langlands.TraceFormula.CuspidalCyclicBaseChangeLiftAnyDegreeProof

/-!
# Cyclic base change of unitary supercuspidal supports

The theorem `cyclicBaseChangeUnitarySupportComparison` proves
`CyclicBaseChangeUnitarySupportComparisonStatement`: for a cyclic extension `E/F` of prime
degree, unramified at the infinite places, and a finite place `v` of `F` with a single place
`w` of `E` above it, the local
supercuspidal support at `w` of a unitary weak base change is the image under the certified
lattice map of the support at `v`, when both supports consist of unitary supercuspidal
classes (Arthur–Clozel 1989, Chapter III, Theorem 5.1, in support form).

It applies `cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift` to the theorems
proving `CuspidalCyclicBaseChangeLiftAnyDegreeStatement` and
`IsobaricWeakBaseChangeLocalSupportStatement`.
-/

universe uK uV uP

namespace Langlands.Automorphic.IsobaricData

/-- **Cyclic base change of unitary supports.** At a finite place with a single place above
it in a cyclic extension of prime degree, the local supercuspidal support of a unitary weak
base change is the certified lattice image of the support below, when both supports consist
of unitary supercuspidal classes. -/
theorem cyclicBaseChangeUnitarySupportComparison :
    CyclicBaseChangeUnitarySupportComparisonInTypeStatement.{uK, uV, uP} :=
  cyclicBaseChangeUnitarySupportComparison_of_cuspidalLift
    TraceFormula.cuspidalCyclicBaseChangeLiftAnyDegree
    Unramified.isobaricWeakBaseChangeLocalSupport

end Langlands.Automorphic.IsobaricData
