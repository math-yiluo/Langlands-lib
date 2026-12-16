import Langlands.Endoscopy.Classical.SplitBCStatement
import Langlands.Endoscopy.Classical.SplitBCFlagProof
import Langlands.Endoscopy.Classical.SplitBCTorusProof
import Langlands.Endoscopy.Classical.SplitBCRootProof
import Langlands.Endoscopy.Classical.SplitBCConjugationProof
import Langlands.Endoscopy.Classical.SplitBCCoordinateProof
import Langlands.Endoscopy.Classical.SplitBCWhittakerProof
import Langlands.Endoscopy.Classical.SplitBCRankOneProof
import Langlands.Endoscopy.Classical.SplitBCBlockFormProof
import Langlands.Endoscopy.Classical.SplitBCSignedFormProof
import Langlands.Endoscopy.Classical.SplitBCDualProof

namespace Langlands.Endoscopy.SplitBC

universe u

/-- The matrix splitting, pinned character and dual parameter comparisons for
split symplectic and odd special orthogonal groups. -/
theorem splittingStatement : SplittingStatement.{u} :=
  ⟨flagStatement, torusStatement, root, conjugation, coordinateStatement,
    whittakerStatement, rankOne, blockForm, signedForm, dualStatement⟩

end Langlands.Endoscopy.SplitBC
