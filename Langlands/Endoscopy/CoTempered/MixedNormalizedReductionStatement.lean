import Langlands.Endoscopy.CoTempered.MixedPairInputs

/-! # Reduction of the normalized side of the mixed comparison to its inputs -/

namespace Langlands.Endoscopy.CoTempered

universe u t l

/-- The normalized side of the inductive step of AGIKMS Proposition 4.5.2 on `GL_N(E)`
(`MixedNormalizedStatement`) follows from: the realization of Arthur's action on a product of
two Arthur rows by the twisted normalized operator (`MixedPairArthurStatement`), holomorphy at
`(0, 0)` of the twisted operator on `hat × Î₀` normalized by `(hat, tgt₀)`
(`MixedMiddleHolomorphyStatement`), the identification of the cokernel of `j₀ : low → Î₀`
(`MixedMiddleStructureStatement`), the change of normalization from `(hat, low)` to
`(hat, tgt₀)` on `hat × low` (`MixedPairRenormalizationStatement`) and the case of a single
mixed block (`MixedNormalizedSingleStatement`). -/
def MixedNormalizedReductionStatement : Prop :=
  MixedPairArthurStatement.{u,t,l} → MixedMiddleHolomorphyStatement.{u,t,l} →
    MixedMiddleStructureStatement.{u,t,l} → MixedPairRenormalizationStatement.{u,t,l} →
    MixedNormalizedSingleStatement.{u,t,l} → MixedNormalizedStatement.{u,t,l}

end Langlands.Endoscopy.CoTempered
