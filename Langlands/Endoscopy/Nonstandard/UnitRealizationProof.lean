import Langlands.Endoscopy.Nonstandard.UnitRealizationStepsProof
import Langlands.Endoscopy.Nonstandard.RealizationBoundsProof
import Langlands.Endoscopy.Nonstandard.UnramifiedActionProof
import Langlands.Endoscopy.Nonstandard.HyperspecialFamilyProof
import Langlands.Endoscopy.Nonstandard.UnitRealizationMassesProof
import Langlands.Endoscopy.Nonstandard.CentralizerMassProof
import Langlands.Endoscopy.Nonstandard.CentralizerIsogenyProof

/-! # The characteristic-zero realization at the full Levi pair

`Realization.unitRealizationReduction` combines the rank bounds, unramified
action, hyperspecial families and matched normalizations to prove
`UnitRealizationStatement`. -/

namespace Langlands.Endoscopy.Nonstandard.PrescribedDiagrams

/-- The characteristic-zero realization of the nonstandard unit identity at
the full Levi pair (Waldspurger, *L'endoscopie tordue n'est pas si tordue*,
§§1.7, 4.10). -/
theorem unitRealization : UnitRealizationStatement :=
  Realization.unitRealizationReduction Realization.realizationBounds
    Realization.unramifiedAction Realization.hyperspecialFamily
    (Realization.matchedPositiveReduction
      (Realization.matchedMassReduction Realization.centralizerIsogeny))

end Langlands.Endoscopy.Nonstandard.PrescribedDiagrams
