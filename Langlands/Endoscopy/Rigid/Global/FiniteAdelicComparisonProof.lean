import Langlands.Endoscopy.Rigid.Global.FiniteAdelicReduction
import Langlands.Endoscopy.Rigid.Global.FiniteLocalComparisonProof
import Langlands.Endoscopy.Rigid.Global.AdelicLevelDetectionProof

/-! # Adelic image of a distinguished finite rigid class -/

namespace Langlands.Endoscopy.Rigid.Global

universe u

/-- A distinguished class and the family of canonical local extensions
give the same adelic class in the two-term resolution at a finite index. -/
theorem finiteAdelicComparison : FiniteAdelicComparisonStatement.{u} :=
  finiteAdelicComparison_of_local finiteLocalComparison AdelicLevel.detection

end Langlands.Endoscopy.Rigid.Global
