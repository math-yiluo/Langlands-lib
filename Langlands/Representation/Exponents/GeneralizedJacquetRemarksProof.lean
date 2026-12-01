import Langlands.Representation.Exponents.GeneralizedJacquetRemarksReduction
import Langlands.Representation.Exponents.UniformCompressionStabilization

/-! # Renard VI.9.1: the bound `b ≤ c(G, K)` and Remarks 1–2

This module proves `GeneralizedJacquetRemarksStatement` (Renard 2026, VI.9.1, the last
sentence of the Proposition and Remarques 1 and 2) for the dynamic parabolic of a
cocharacter, at arbitrary independent field and carrier universes. The proof applies the
reduction `generalizedJacquetRemarks_of_uniformStabilization` to the uniform stabilization
theorem `uniformCompressionStabilization`.
-/

namespace Langlands.Aubert.General.RationalPointFamily

universe u v

/-- Renard VI.9.1, the bound `b ≤ c(G, K)` and Remarks 1 and 2, for the dynamic parabolic of
a cocharacter: the reduction `generalizedJacquetRemarks_of_uniformStabilization` applied to
the uniform stabilization Proposition `uniformCompressionStabilization`. -/
theorem generalizedJacquetRemarks : GeneralizedJacquetRemarksStatement.{u, v} :=
  generalizedJacquetRemarks_of_uniformStabilization uniformCompressionStabilization.{u, v}

end Langlands.Aubert.General.RationalPointFamily
