import Langlands.Endoscopy.Classification.LocalPrincipalCompatibility
import Langlands.Endoscopy.Classification.LocalPrincipalCosetsProof
import Langlands.Endoscopy.Classification.LocalPrincipalLiftsProof
import Langlands.Endoscopy.Classification.LocalPrincipalJacquetProof
import Langlands.Endoscopy.Classification.LocalPrincipalGeometricInductionProof
import Langlands.Endoscopy.Classification.LocalPrincipalReductionProof

namespace Langlands.Endoscopy.Classification.LocalSystem
open PacketTable PacketTable.GLComparison
universe u v w i g r o a b d l

theorem principalCompatibility_of_inputs
    (hc : PrincipalCosetsStatement.{u,v,w,i,g,r,o,a,b,d})
    (hl : DeepLiftsStatement.{u,v,w,i,g,r,o,a,b,d})
    (hj : JacquetStatement.{u,v,w,i,g,r,o,a,b,d})
    (hi : PrincipalGeometricInductionStatement.{u,v,w,i,g,r,o,a,b,d})
    (hr : PrincipalReductionStatement.{u,v,w,i,g,r,o,a,b,d,l}) :
    PrincipalCompatibilityStatement.{u,v,w,i,g,r,o,a,b,d,l} := by
  intro W _ _ L K n U x h c p _ E H Y A _ hθ hu hp hC hF hn
  have hJ := hj Y A (hl Y A hp (hc Y A hC))
  have hI := hi A hθ hu hp hF
  exact hr L U x h c Y A hn hJ hI

/-- Principal twisted transfer commutes with the normalized Aubert sum for the
local system with the specified coset, factor and duality data. -/
theorem principalCompatibility :
    PrincipalCompatibilityStatement.{u,v,w,i,g,r,o,a,b,d,l} :=
  principalCompatibility_of_inputs principalCosets deepLifts principalJacquet
    principalGeometricInduction principalReduction

end Langlands.Endoscopy.Classification.LocalSystem
