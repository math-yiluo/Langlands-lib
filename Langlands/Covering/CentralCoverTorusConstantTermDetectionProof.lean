import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.CentralCoverTorusConstantTermDetectionReduction

/-! # Detection by the inducing constant term for split-torus Eisenstein series -/

universe u v

namespace Langlands.Covering.CentralCover

/-- The constant term along the inducing parabolic detects finite combinations of regularized
line jets of split-torus Eisenstein series on a finite central covering. -/
theorem coverTorusConstantTermDetection : CoverTorusConstantTermDetectionStatement.{u, v} :=
  coverTorusConstantTermDetectionReduction coverEisensteinMeromorphicContinuation

end Langlands.Covering.CentralCover
