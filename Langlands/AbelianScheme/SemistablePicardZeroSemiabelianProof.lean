import Langlands.AbelianScheme.SemistablePicardZeroSemiabelianReduction
import Langlands.AbelianScheme.SemistableNormalizationProof
import Langlands.AbelianScheme.NodalPicardKernelProof
import Langlands.AbelianScheme.NodalPicardLocalLiftProof

/-! # The Picard identity component of a proper semistable curve is semiabelian -/

universe u

namespace Langlands.AbelianScheme

/-- Over an algebraically closed field, the identity component of the Picard scheme of a
proper semistable curve is an extension of an abelian variety by a split torus. -/
theorem semistablePicardZeroSemiabelian : SemistablePicardZeroSemiabelianStatement.{u} :=
  semistablePicardZeroSemiabelianReduction
    semistableNormalization nodalPicardKernel nodalPicardLocalLift

end Langlands.AbelianScheme
