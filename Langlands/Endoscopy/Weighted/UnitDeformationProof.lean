import Langlands.Endoscopy.Weighted.UnitDeformationReduction
import Langlands.Endoscopy.Weighted.OrbitAssemblyProof
import Langlands.Endoscopy.Weighted.OuterFiberProof

/-! # The deformed sum of twisted unit integrals: proof -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe t m e v y z

/-- The integral comparison and the limit of the deformed sum, by the outer
descent and the assembly limit for corrected orbital integrals. -/
theorem unitDeformation : UnitDeformationStatement.{t,m,e,v,y,z} :=
  unitDeformation_of outerFiberStatement orbitAssembly.2

end Langlands.Endoscopy.Weighted.Unramified
