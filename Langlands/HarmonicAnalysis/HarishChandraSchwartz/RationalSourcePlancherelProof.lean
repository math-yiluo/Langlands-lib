import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourcePlancherelAssemblyProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceComponentContinuityProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInverseProof

/-! # The source Plancherel theorems of Waldspurger VII.2.5 and VIII.1 -/

universe u uV

namespace Langlands.HarishChandraSchwartz

/-- **Waldspurger, Théorèmes VII.2.5, VIII.1.1 and VIII.1.2 and formula VIII.1 (3), at the
source compact and measures, with their specialization and realization for `GL_n` at
`GL_n(𝒪_F)`.** The reduction `rationalSourcePlancherelReduction` applied to the continuity of
the wave-packet map of Proposition VI.3.1 (`rationalSourceComponentContinuity`) and to the
inverse identity of Théorème VII.2.5 (`rationalSourceSynthesisInverse`). -/
theorem rationalSourcePlancherel : RationalSourcePlancherelStatement.{u, uV} :=
  rationalSourcePlancherelReduction rationalSourceComponentContinuity
    rationalSourceSynthesisInverse

end Langlands.HarishChandraSchwartz
