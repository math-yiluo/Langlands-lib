import Langlands.Endoscopy.Global.AuxiliaryDominationReduction
import Langlands.Endoscopy.Global.AuxiliaryDualMatrix
import Langlands.Endoscopy.Global.AuxiliaryFamilyConstruction
import Langlands.Endoscopy.Global.InducedTorusProductUnramifiedProof
import Langlands.Endoscopy.Global.ZExtensionUnramifiedProof
import Langlands.GroupScheme.ZExtensionQuasiSplitProof

namespace Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached

/-- Two attached auxiliary data admit a single fibre product comparison that
is unramified outside every common exceptional set. -/
theorem domination {F : Type} [Field F] [NumberField F] : DominationStatement (F := F) :=
  AuxiliaryDualFibre.domination auxiliaryDualFibre (AuxiliaryFamily.existence (F := F))
    GroupScheme.zExtensionQuasiSplit zExtensionUnramified inducedTorusProductUnramified

end Langlands.Endoscopy.Global.Realization.QuasiSplitAuxiliary.Attached
