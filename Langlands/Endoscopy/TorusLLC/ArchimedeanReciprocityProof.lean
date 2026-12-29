import Langlands.Endoscopy.TorusLLC.Statement
import Langlands.Endoscopy.TorusLLC.RealReciprocity
import Langlands.Endoscopy.TorusLLC.Complex

namespace Langlands.Endoscopy.TorusLLC

/-- Real and complex reciprocity give the abelianization maps on all finite subextensions. -/
theorem archimedeanReciprocity : ArchimedeanReciprocityStatement :=
  ⟨realReciprocity_abelianization, complexReciprocity_abelianization⟩

end Langlands.Endoscopy.TorusLLC
