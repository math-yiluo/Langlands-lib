import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyReduction
import Langlands.Stabilization.Local.WeightedPadic.GradedMackeyExpansionProof
import Langlands.Stabilization.Local.WeightedPadic.FullOrbitProof
import Langlands.Stabilization.Local.WeightedPadic.GradedProperOrbitProof
import Langlands.Stabilization.Local.WeightedPadic.GradedParabolicReductionProof
import Langlands.Stabilization.Local.WeightedPadic.GradedParabolicTransportProof
import Langlands.Stabilization.Local.WeightedPadic.TwistedOrbitalDensity
import Langlands.Stabilization.Local.WeightedPadic.TwistedSingularOrbitalProof

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded

universe u

/-- Leading tempered terms of the normalized twisted Jacquet trace modulo proper induction. -/
theorem mackey : Mackey.{u} := by
  intro F _ _ _ _ _ M hM
  exact Cells.reduction Cells.expansion Cells.fullOrbit Cells.properOrbit
    (Cells.parabolicConjugationReduction Cells.transportConstantTerm
      (twistedDensity_of_singular twistedSingularOrbital)) hM

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Graded
