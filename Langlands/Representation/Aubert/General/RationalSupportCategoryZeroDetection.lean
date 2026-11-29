import Langlands.Representation.Aubert.General.RationalSupportCategoryZeroDetectionProof
import Langlands.Representation.Aubert.General.RationalCuspidalJacquetFactorProof

/-! # Zero detection on the actual rational-point support categories: proof -/

universe u v

namespace Langlands.Aubert.General.RationalPointFamily

/-- Aubert's erratum (1996, p. 4687), first sentence of the corrected proof,
for one object, on the actual standard rational-point families: a smooth
representation in the actual support category `Alg({I})` whose actual
normalized Jacquet modules along all associated standard Levis vanish is
zero. The conditional reduction to cuspidal Jacquet-factor extraction is
applied to the proved extraction theorem. -/
theorem rationalSupportCategoryZeroDetection :
    RationalSupportCategoryZeroDetectionStatement.{u, v} :=
  rationalSupportCategoryZeroDetection_of_cuspidalFactors
    rationalCuspidalJacquetFactorExtraction

end Langlands.Aubert.General.RationalPointFamily
