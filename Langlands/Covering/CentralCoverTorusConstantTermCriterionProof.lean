import Langlands.Covering.CentralCoverEisensteinMeromorphicContinuation
import Langlands.Covering.CentralCoverTorusConstantTermCriterionReduction
import Langlands.Covering.CentralCoverTorusConstantTermDetectionReduction
import Langlands.Covering.CentralCoverTorusContinuedConstantTermProof

/-! # The constant-term criterion for split torus Eisenstein series on finite central coverings

`coverTorusConstantTermCriterion` proves `CoverTorusConstantTermCriterionStatement` by applying
`coverTorusConstantTermCriterionReduction` to two results. The first is detection by the constant
term along `P`, which `coverTorusConstantTermDetectionReduction` derives from the Fréchet
meromorphic continuation `coverEisensteinMeromorphicContinuation`. The second is the continued
constant term along `P`, `coverTorusContinuedConstantTerm`.
-/

universe u v

namespace Langlands.Covering.CentralCover

/-- The constant-term criterion for split torus Eisenstein series on finite central coverings. -/
theorem coverTorusConstantTermCriterion : CoverTorusConstantTermCriterionStatement.{u, v} :=
  coverTorusConstantTermCriterionReduction
    (coverTorusConstantTermDetectionReduction coverEisensteinMeromorphicContinuation)
    coverTorusContinuedConstantTerm

end Langlands.Covering.CentralCover
