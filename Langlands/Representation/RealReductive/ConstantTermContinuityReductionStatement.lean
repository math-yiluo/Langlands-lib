import Langlands.Representation.RealReductive.ConjugationAverageSchwartzStatement
import Langlands.Representation.RealReductive.ConstantTermContinuityStatement
import Langlands.Representation.RealReductive.ConstantTermXiEstimateStatement

/-!
# Reduction of the continuity of the constant term

The continuity of the constant term of the `K`-conjugation average
(`ConstantTermContinuityStatement`; Wallach 1988, 7.2.1, printed p. 231) follows from two inputs:
the continuity of the `K`-conjugation average on the Schwartz space
(`ConjugationAverageSchwartzStatement`) and Harish-Chandra's estimate of the spherical function
along the nilradical (`ConstantTermXiEstimateStatement`; Harish-Chandra 1975, §10, Lemma 2,
printed p. 130).
-/

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- **Reduction of the continuity of the constant term** to its two analytic inputs: if the
`K`-conjugation average maps the Schwartz space of every `⁰G` continuously into itself
(`ConjugationAverageSchwartzStatement`) and Harish-Chandra's estimate of `Ξ` along the nilradical
holds for every parabolic pair (`ConstantTermXiEstimateStatement`), then the constant term of the
`K`-conjugation average is continuous from `𝒞(⁰G)` into the Schwartz space of the Levi slice
(`ConstantTermContinuityStatement`). This is the route of Wallach 1988, proof of 7.2.1,
printed pp. 231–233. -/
def ConstantTermContinuityReductionStatement : Prop :=
  ConjugationAverageSchwartzStatement.{u, v} → ConstantTermXiEstimateStatement.{u, v} →
    ConstantTermContinuityStatement.{u, v}

end Langlands.RealReductive
