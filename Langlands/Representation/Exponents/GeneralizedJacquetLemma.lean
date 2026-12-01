import Langlands.Representation.Exponents.GeneralizedJacquetReduction
import Langlands.Representation.Exponents.UniformCompressionStabilization

/-! # Renard VI.9.1: the generalized Jacquet lemma for dynamic parabolics

This module proves `GeneralizedJacquetLemmaStatement` (Renard 2026, VI.9.1 Theorem) for
the dynamic parabolic of a cocharacter, at arbitrary independent field and carrier
universes: for every smooth complex representation, the Jacquet quotient maps the
`K`-fixed vectors onto the `K ∩ M`-fixed vectors of the Jacquet module. No admissibility,
finite length, finite generation or finite-dimensionality is assumed of the
representation.
-/

namespace Langlands.Aubert.General.RationalPointFamily

universe u v

/-- Renard VI.9.1 Theorem (generalized Jacquet lemma) for dynamic parabolics: the
published deduction from uniform stabilization of compact compression, applied to the
proof of that stabilization (Renard VI.9.1 Proposition). -/
theorem generalizedJacquetLemma : GeneralizedJacquetLemmaStatement.{u, v} :=
  generalizedJacquetLemma_of_uniformCompressionStabilization
    uniformCompressionStabilization.{u, v}

end Langlands.Aubert.General.RationalPointFamily
