import Langlands.AbelianScheme.CurvePicardZeroAlbaneseProof
import Langlands.AbelianScheme.SemistableCurveGeometricFibreProof
import Langlands.AbelianScheme.SemistableJacobianSemiabelianModelReduction
import Langlands.AbelianScheme.SemistablePicardZeroModelProof
import Langlands.AbelianScheme.SemistablePicardZeroSemiabelianProof

/-! # Semiabelian group model of a semistable Jacobian -/

universe u

namespace Langlands.AbelianScheme

/-- The Picard identity component of a semistable model gives a smooth, separated,
quasi-compact group model of the Jacobian with geometric semiabelian reduction. -/
theorem semistableJacobianSemiabelianModel : SemistableJacobianSemiabelianModelStatement.{u} :=
  semistableJacobianSemiabelianModelReduction semistablePicardZeroModel curvePicardZeroAlbanese
    semistableCurveGeometricFibre semistablePicardZeroSemiabelian

end Langlands.AbelianScheme
