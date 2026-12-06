import Langlands.Correspondence.Laumon.CurvePerverseOriginGenericConeReduction
import Langlands.Correspondence.Laumon.CurvePerverseOriginSpecializationMonoProof

/-! # The lisse generic specialization cone of a perverse complex -/

universe u

namespace Langlands.Henniart.Laumon

/-- The generic cone of specialization of a curve-perverse complex at the origin
is a lisse sheaf in cohomological degree `−1`. -/
theorem curvePerverseOriginGenericCone : CurvePerverseOriginGenericConeStatement.{u} :=
  curvePerverseOriginGenericConeReduction curvePerverseOriginSpecializationMono

end Langlands.Henniart.Laumon
