import Langlands.Endoscopy.Weighted.FacetGradeKernelVolumeReduction
import Langlands.Endoscopy.Weighted.FacetLatticeMassProductProof
import Langlands.Endoscopy.Weighted.FacetGradeKernelLieMassProof

/-! # Position independence of the normalized grade-kernel volume -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The grade-kernel mass times the square root of the depth-zero grade
cardinality is independent of the position. -/
theorem gradeKernelVolume : GradeKernelVolumeStatement.{i,x,y,r,u} :=
  gradeKernelVolume_of_inputs latticeMassProduct gradeKernelLieMass

end Langlands.Endoscopy.Weighted.Facet
