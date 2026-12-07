import Langlands.Representation.NormalizedIntertwining.Archimedean.Cocycle
import Langlands.Representation.NormalizedIntertwining.Archimedean.TemperedHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesAdjacentHolomorphy
import Langlands.Representation.NormalizedIntertwining.Archimedean.DiscreteSeriesSegmentInputs

/-!
# Reduction of MW Proposition I.10 for discrete series to adjacent transpositions

For `F = ℝ` and `F = ℂ`: Mœglin–Waldspurger's Proposition I.10, printed p. 639, for discrete
series blocks (`DiscreteSeriesHolomorphyStatement`) follows from the cocycle relation §I.1 (1)
(`NormalizedCocycleStatement`), holomorphy and nonvanishing for tempered blocks §I.1 (2)
(`TemperedHolomorphyStatement`) and holomorphy of the operator exchanging two adjacent
discrete series `δ_i[s_i]`, `δ_{i+1}[s_{i+1}]` with `|Re(s_i - s_{i+1})| < 1`, MW Lemmas I.7
and I.5 (ii) (`DiscreteSeriesAdjacentHolomorphyStatement`). See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- The archimedean cocycle relation MW §I.1 (1), holomorphy and nonvanishing for tempered
blocks MW §I.1 (2), and holomorphy of the normalized operator of an adjacent transposition of
discrete series with `|Re(s_i - s_{i+1})| < 1` (MW Lemmas I.7 and I.5 (ii)) imply MW
Proposition I.10 for discrete series blocks, for `GL_N(ℝ)` and for `GL_N(ℂ)`. -/
def DiscreteSeriesHolomorphyReductionStatement : Prop :=
  Langlands.NormalizedIntertwining.Archimedean.NormalizedCocycleStatement →
  Langlands.NormalizedIntertwining.Archimedean.TemperedHolomorphyStatement →
  Langlands.NormalizedIntertwining.Archimedean.DiscreteSeriesAdjacentHolomorphyStatement →
    Langlands.NormalizedIntertwining.Archimedean.DiscreteSeriesHolomorphyStatement

end Langlands.NormalizedIntertwining.Archimedean
