import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInverseAssembly
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceComponentVanishingProof
import Langlands.GroupScheme.Rational.SemistandardWeylConjugacyCoverageProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceInvariantFourierWeylSumProof

/-! # Waldspurger VII.2.5 at the source compact -/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- VII.2.5 at the source compact from VII.2.1 for invariant families; VII.2.3 and the
Weyl conjugacy coverage are supplied by their published proofs. -/
theorem rationalSourceSynthesisInverse_of_invariantFourierWeylSum
    (h1 : RationalSourceInvariantFourierWeylSumStatement.{u, uV}) :
    RationalSourceSynthesisInverseStatement.{u, uV} :=
  RationalSemistandard.SourceSynthesisInverse.rationalSourceSynthesisInverse_of_inputs h1
    rationalSourceComponentVanishing GroupScheme.semistandardWeylConjugacyCoverage

/-- **Waldspurger, Théorème VII.2.5, second assertion, at the source compact and measures.**
For every Weyl section comparison `C`, under the hypotheses of
`SynthesisInverse.SynthesisInverseStatement`, the Fourier family of the synthesis of a
`C`-invariant finite-support smooth family is that family. Proposition VII.2.1 for invariant
families is supplied by `rationalSourceInvariantFourierWeylSum`. -/
theorem rationalSourceSynthesisInverse :
    RationalSourceSynthesisInverseStatement.{u, uV} :=
  rationalSourceSynthesisInverse_of_invariantFourierWeylSum rationalSourceInvariantFourierWeylSum

end Langlands.HarishChandraSchwartz
