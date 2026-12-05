import Langlands.Automorphic.Unramified.CyclicBaseChangeUnitarySupportComparisonReductionStatement
import Langlands.Automorphic.Unramified.CyclicBaseChangeLocalSupportComparison

/-! # Cyclic base change comparison for unitary supports from the strong support statement

Proof of `IsobaricData.CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement`.
-/

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.IsobaricData

/-- **Cyclic base change comparison for unitary supports from the strong support
statement.** Clause N′ of `Unramified.CyclicStrongBaseChangeSupportStatement` gives the
lattice comparison for all attached supports (`cyclicBaseChangeLatticeMap_localSupport`);
the hypotheses on `Ch`, on the infinite places and on unitarity of the supports are not
used. -/
theorem cyclicBaseChangeUnitarySupportComparison_of_strongSupport :
    CyclicBaseChangeUnitarySupportComparisonFromStrongSupportStatement.{uK, uV, uF, uE, uP, uQ} := by
  intro hStrong p _ S Ch _ hcert F E _ _ _ _ _ _ _ _ _ _ hdeg DF DE hDF hDE hweak v w hw
    hpF hpE αF αE hα sF sE hsF hsE _ _
  exact cyclicBaseChangeLatticeMap_localSupport hStrong p S Ch hcert F E hdeg DF DE hDF hDE
    hweak v w hw hpF hpE αF αE hα sF sE hsF hsE

end Langlands.Automorphic.IsobaricData
