import Langlands.Endoscopy.Weighted.FacetGeometricFixer
import Langlands.Endoscopy.Weighted.FacetOriginModelExistenceProof
import Langlands.Endoscopy.Weighted.FacetShiftProof
import Langlands.Endoscopy.Weighted.FacetOriginEquivariantProof
import Langlands.Endoscopy.Weighted.FacetOriginKernelOpenProof
import Langlands.Endoscopy.Weighted.FacetOriginFixerIntegral
import Langlands.Endoscopy.Weighted.FacetOriginInertiaFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginFrobeniusFixedProof
import Langlands.Endoscopy.Weighted.FacetOriginSurjectiveProof

/-! # Reduction of the full fixer to a descended grading -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- The full fixer reduces onto the rational group of any grading descending
the standard geometric grading, with open kernel and equivariant leading terms. -/
theorem geometricReduction : GeometricReductionStatement.{i,x,y,r,u} :=
  geometricReduction_of_fixer (geometricFixerReduction_of_point
    (geometricPointReduction_of_origin originModelExistence shiftExistence originFixerIntegral
      originInertiaFixed originFrobeniusFixed originEquivariant originKernelOpen originSurjective))

end Langlands.Endoscopy.Weighted.Facet
