import Langlands.Representation.NormalizedIntertwining.BlockDiagonalNormalization
import Langlands.Representation.NormalizedIntertwining.BlockDiagonalHolomorphy

/-!
# Proof of `BlockDiagonalHolomorphyStatement`

Normalized operators in stages for block-diagonal permutations: the family in stages built from
regular normalized presentations of the inner operators is a normalized presentation of the
block-diagonal operator, regular at the flattened parameter. See the paired Markdown.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

universe uF uV

/-- Normalized operators in stages for block-diagonal permutations. -/
theorem blockDiagonalHolomorphy : BlockDiagonalHolomorphyStatement.{uF, uV} := by
  intro p _ F ψ ν N B S δ hδ σ u hu
  choose Q hQ hreg using hu
  exact ⟨stagesFamily F.canonicalTopologicalData B S δ σ Q,
    isNormalizedPresentation_stagesFamily ψ ν B S δ σ hδ Q hQ,
    stagesFamily_isRegularAt F.canonicalTopologicalData B S δ σ Q u hreg⟩


end Langlands.NormalizedIntertwining
