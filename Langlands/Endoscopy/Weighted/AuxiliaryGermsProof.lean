import Langlands.Endoscopy.Weighted.AuxiliaryGermsReduction
import Langlands.Endoscopy.Weighted.CentralSupportProof
import Langlands.Endoscopy.Weighted.EquisingularSlicesProof

/-! # Auxiliary germ expansions and the class germs of the induced identity -/

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t e l s k

/-- Transport of the diagonal germ along each lift, the simultaneous auxiliary
expansions for one stable germ, and the class germs of the induced identity. -/
theorem auxiliaryGerms : AuxiliaryGermsStatement.{u,v,w,t,e,l,s,k} :=
  have hA := auxiliaryExpansion_of uniformCells equisingularDiagonal
  ⟨liftGermTransport, hA, classGerm_of hA equisingularDiagonal⟩

end Langlands.Endoscopy.Weighted.Unramified
