import Langlands.Endoscopy.Weighted.FacetFixerImage
import Langlands.Endoscopy.Weighted.FacetKernelOpenProof

/-! # Openness of the kernel of the action on all grades -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The kernel of the full fixer's action on all grades is open. -/
theorem gradeKernelOpen : GradeKernelOpenStatement.{i,x,y,r,u} := by
  intro D W R k _ _ F _ _ _ _ A B P C w t v N hp hr hw ht f hv
  rw [Chart.Coordinates.gradeKernel, Chart.Coordinates.gradePerm_ker_eq]
  exact kernelOpen hp hr hw ht hv f

end Langlands.Endoscopy.Weighted.Facet
