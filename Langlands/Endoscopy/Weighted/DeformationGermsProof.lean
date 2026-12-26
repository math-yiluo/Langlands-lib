import Langlands.Endoscopy.Weighted.DeformationGermsReduction
import Langlands.Endoscopy.Weighted.UnitDeformationReduction
import Langlands.Endoscopy.Weighted.OuterFiberProof
import Langlands.Endoscopy.Weighted.OrbitAssemblyProof

/-! # Ordinary unit germs from the two deformations by twisted unit integrals -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v t s e m x y z

/-- Compact values on the original center, orbit charts on the smaller
centers, the ordinary descent and estimate, and the expansion on the
geometric span, from the families of twisted unit integrals on both centers. -/
theorem deformationGerms : DeformationGermsStatement.{u,v,t,s,e,m,x,y,z} :=
  deformationGerms_of (unitSum_of outerFiberStatement assemblyLimit)

end Langlands.Endoscopy.Weighted.Unramified
