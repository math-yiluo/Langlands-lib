import Langlands.Endoscopy.Weighted.FacetGradeKernelLieMassReduction
import Langlands.Endoscopy.Weighted.FacetSeparatingDirectionProof
import Langlands.Endoscopy.Weighted.FacetGradeKernelStepIndexProof

/-! # Grade-kernel masses and strict depth-zero Lie lattices -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- With one Haar measure on the Lie algebra, the grade-kernel volumes at
two positions are proportional to the corresponding strict lattice masses. -/
theorem gradeKernelLieMass : GradeKernelLieMassStatement.{i,x,y,r,u} :=
  gradeKernelLieMass_of_steps separatingDirection gradeKernelStepIndex

end Langlands.Endoscopy.Weighted.Facet
