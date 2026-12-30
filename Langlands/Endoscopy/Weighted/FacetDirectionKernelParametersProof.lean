import Langlands.CommutativeAlgebra.HenselianParametersProof
import Langlands.Endoscopy.Weighted.FacetOriginParametersProof
import Langlands.Endoscopy.Weighted.FacetMotionParameterFibre
import Langlands.Endoscopy.Weighted.FacetMotionParameterShift

/-! # Tame parameters on a coset of the direction kernel -/

namespace Langlands.Endoscopy.Weighted.Facet

universe i x y r u

/-- Impose the transport equations on the translated origin chart. -/
theorem directionKernelParameters : DirectionKernelParametersStatement.{i,x,y,r,u} := by
  intro D I R k _ _ N hp hr F _ _ _ _ A B P W C t S ht _ _ _ _ M v w hv _ hv' hw' hd a b ha hb
    z L hL x hx hl _
  exact M.direction_parameters_of_detection CommutativeAlgebra.henselianParameters
    (OriginFibre.parameter_detection hp hr ht hv M ha.shift _
      (Chart.OriginModel.ratio_tame ht ha hb hd) (M.ratio_integral ht ha hb hd)) hL hx hl

end Langlands.Endoscopy.Weighted.Facet
