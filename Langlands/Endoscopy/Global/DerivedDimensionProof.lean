import Langlands.Endoscopy.Global.DerivedDimensionReductionProof
import Langlands.GroupScheme.Lie.DerivedCorootDimensionProof
import Langlands.Stabilization.StandardModel.MatrixRootSubgroupGenerationProof
import Langlands.Stabilization.StandardModel.MatrixTorusConjugacyProof
import Langlands.Stabilization.StandardModel.SemisimpleCentralizerTorusProof
import Langlands.Stabilization.Elliptic.DualGroupQuasiSplitDeterminationProof

/-! # Derived dimensions in endoscopy -/

namespace Langlands.Endoscopy.Global.Realization

set_option autoImplicit false

/-- The derived dimension of the endoscopic group is bounded by that of each
ambient component. Equality implies that the endoscopic group is isomorphic to
the quasi-split inner form. -/
theorem derivedDimension_le {F : Type} [Field F] [NumberField F] :
    DerivedDimensionStatement (F := F) :=
  derivedDimensionReduction Stabilization.StandardModel.matrixMaximalTorusConjugacy
    GroupScheme.derivedLieDimensionCoroot.{0, 0}
    Stabilization.StandardModel.semisimpleCentralizerTorusCentralizer
    Stabilization.StandardModel.matrixRootSubgroupGeneration
    Stabilization.Elliptic.dualGroupQuasiSplitDetermination F

end Langlands.Endoscopy.Global.Realization
