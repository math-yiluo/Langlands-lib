import Langlands.Representation.NormalizedIntertwining.Archimedean.SegmentDiagramInputs
import Langlands.Representation.Archimedean.RealLanglandsQuotientUniqueStatement

/-!
# Reduction of the archimedean segment realization to the uniqueness of real parameters

The realization of Mœglin–Waldspurger (1989), §I.8, p. 633, and §I.11, p. 640, for `F = ℝ`
and `F = ℂ` (`SegmentRealizationStatement`) follows from the uniqueness of the Langlands
parameters of irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-modules
(`Langlands.Archimedean.RealLanglandsQuotientUniqueStatement`, Knapp 1994, Theorem 1 (c)).
See the paired Markdown.
-/

namespace Langlands.NormalizedIntertwining.Archimedean

/-- MW §I.8 and §I.11 realization for `GL_N(ℝ)` and `GL_N(ℂ)` follows from the uniqueness, up
to order, of the Langlands parameters of irreducible admissible `(𝔤𝔩_n(ℝ), O(n))`-modules on
spaces of the universe `Type`, the universe of the `K`-finite functions of a block. -/
def SegmentRealizationReductionStatement : Prop :=
  Langlands.Archimedean.RealLanglandsQuotientUniqueStatement.{0} → SegmentRealizationStatement

end Langlands.NormalizedIntertwining.Archimedean
