import Langlands.Stabilization.Local.WeightedPadic.GradedParabolicReductionProof
import Langlands.Stabilization.Local.WeightedPadic.GradedParabolicTransportProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedOrbitalDensity
import Langlands.Stabilization.Local.WeightedPadic.TwistedSingularOrbitalProof

/-! # Conjugation and change of parabolic for induced twisted traces -/

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells

universe u

/-- Normalized induction of admissible twisted traces respects conjugation and
change of parabolic, with the prescribed correction to the intertwiner. -/
theorem parabolicConjugation : ParabolicConjugation.{u} :=
  parabolicConjugationReduction transportConstantTerm
    (twistedDensity_of_singular twistedSingularOrbital)

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded.Cells
