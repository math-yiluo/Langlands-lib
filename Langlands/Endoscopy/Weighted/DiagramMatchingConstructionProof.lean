import Langlands.Endoscopy.Weighted.DiagramMatchingConstruction
import Langlands.Endoscopy.Weighted.DiagramCentralizerLeviProof
import Langlands.Endoscopy.Weighted.DiagramGeometricAlignmentProof
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Endoscopy.Weighted.DiagramMatchingClassesProof
import Langlands.Endoscopy.Weighted.DiagramCommonClassesProof

/-! # Proof of the construction of the compact matching family from the ambient diagram -/

namespace Langlands.Endoscopy.Weighted

universe a b d e m v

/-- Applying `DiagramMatchingConstruction.of_components` to the five component
proofs constructs the compact matching family on the original row from the ambient diagram. -/
theorem diagramMatchingConstruction : DiagramMatchingConstructionStatement.{a,b,d,e,m,v} :=
  DiagramMatchingConstruction.of_components diagramCentralizerLevi diagramGeometricAlignment
    diagramGeometricClass diagramMatchingClasses diagramCommonClasses

end Langlands.Endoscopy.Weighted
