import Langlands.AbelianScheme.SemistablePicardZeroAlgebraicSpaceReduction
import Langlands.AbelianScheme.SemistablePicardZeroSeparatedProof

/-! # The semistable Picard identity component as an algebraic space -/

universe u

namespace Langlands.AbelianScheme

/-- The fibrewise Picard identity subgroup is a smooth separated algebraic space with a
quasi-compact smooth étale atlas and connected represented field fibres. -/
theorem semistablePicardZeroAlgebraicSpace : SemistablePicardZeroAlgebraicSpaceStatement.{u} :=
  semistablePicardZeroAlgebraicSpace_of_separated semistablePicardZeroSeparated

end Langlands.AbelianScheme
