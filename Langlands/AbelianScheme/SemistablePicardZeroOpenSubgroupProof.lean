import Langlands.AbelianScheme.SemistablePicardZeroOpenSubgroupReduction
import Langlands.AbelianScheme.SemistablePicardZeroAlgebraicSpaceProof
import Langlands.AlgebraicGeometry.AlgebraicSpace.DiscreteValuationGroupSpaceSchemeProof

/-! # The open Picard identity subgroup of a semistable curve over a DVR -/

universe u

namespace Langlands.AbelianScheme

/-- The fibrewise identity component of the Picard functor of a semistable curve over a
discrete valuation ring is represented by a smooth separated quasi-compact commutative
group scheme with geometrically connected fibres, mapping by an open immersion and a group
homomorphism on points into the Picard functor. -/
theorem semistablePicardZeroOpenSubgroup : SemistablePicardZeroOpenSubgroupStatement.{u} :=
  semistablePicardZeroOpenSubgroup_of_algebraicSpace semistablePicardZeroAlgebraicSpace
    Langlands.AlgebraicGeometry.AlgebraicSpace.discreteValuationGroupSpaceScheme

end Langlands.AbelianScheme
