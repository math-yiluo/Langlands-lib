import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityEventualReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelChartCoverReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.LevelBaseOpenChartGluingProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.EventualModuliZariskiSheafProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameChartRepresentabilityProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusBaseChangeProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.FrameLocusCoverReduction
import Langlands.AbelianScheme.PolarizedFiniteLevel.CubicFieldEmbeddingProof
import Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelQuasiProjectivityProof

/-!
# Eventual fine representability of ordinary polarized full-level moduli

A proof of `Langlands.AbelianScheme.PolarizedFiniteLevel.LargeLevelRepresentabilityStatement`
(Mumford–Fogarty–Kirwan, *Geometric Invariant Theory*, 3rd ed., Theorem 7.9, in its eventual
form). The proof assembles results proved in the Library: the open frame charts cover the
moduli functor (`largeLevelChartCover`, proved below from frame-chart representability, base
change of frame loci and the Lefschetz covering of frame loci), the functor is a Zariski sheaf at
large level (`eventualModuliZariskiSheaf`), representable open charts of a Zariski sheaf glue
(`levelBaseOpenChartGluing`), and every large-level representing scheme is quasi-projective over
`Spec ℤ[1/n]` (`largeLevelQuasiProjectivity`). See the paired Markdown.
-/

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

/-- **Open frame charts cover the moduli functor at large level.** For positive dimension and
polarization index there is a bound `N` such that, for every level `n ≥ max N 3`, the
ordinary polarized full-level moduli functor is covered by open charts given by level bases,
here the frame charts indexed by families of level coefficient tuples. -/
theorem largeLevelChartCover : LargeLevelChartCoverStatement :=
  largeLevelChartCover_of_frameCharts frameChartRepresentability frameLocusBaseChange.{0}
    (frameLocusCover_of_cubicFieldEmbedding cubicFieldEmbedding.{0} frameLocusBaseChange.{0})

/-- **Eventual fine representability (Mumford–Fogarty–Kirwan, *Geometric Invariant Theory*,
Theorem 7.9).** For positive dimension `g` and polarization index `d`, there is a bound `N`
such that for every level `n ≥ max N 3` the ordinary polarized full-level moduli functor
`moduliFunctor P g d n hd hn` is represented by a level base that is quasi-compact over
`Spec ℤ[1/n]` and admits an immersion over `Spec ℤ[1/n]` into a finite projective space. -/
theorem largeLevelRepresentability : LargeLevelRepresentabilityStatement :=
  largeLevelRepresentability_of_eventualSheaf levelBaseOpenChartGluing
    eventualModuliZariskiSheaf largeLevelChartCover largeLevelQuasiProjectivity

end Langlands.AbelianScheme.PolarizedFiniteLevel
