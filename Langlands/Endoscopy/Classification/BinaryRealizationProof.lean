import Langlands.Endoscopy.Classification.BinaryIntegralProof

/-! # Split binary transfer and principal trace along a ray -/

namespace Langlands.Endoscopy.Classification
universe u v w i h o a

/-- The binary character comparison and the inversion component. -/
theorem binaryRealization : BinaryRealizationStatement.{u,v,w,i,h,o,a} :=
  binaryReduction.{u,v,w,i,h,o,a} binaryIntegral.{u}

end Langlands.Endoscopy.Classification
