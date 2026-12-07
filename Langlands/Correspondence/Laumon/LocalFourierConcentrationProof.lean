import Langlands.Correspondence.Laumon.LocalFourierConcentrationReductionProof
import Langlands.Correspondence.Laumon.LocalFourierChartComparisonProof
import Langlands.Correspondence.Laumon.FourierFiniteCyclesProof
import Langlands.Correspondence.Laumon.StationaryPhaseProof
import Langlands.Correspondence.Laumon.AdicNearbyVanishingStalk
import Langlands.Correspondence.Laumon.LocalFourierRepresentativeProof

/-!
# Support, degree-one concentration and continuity of the local Fourier transforms

Proof of `LocalFourierConcentrationStatement` (Laumon 1987, Proposition (2.4.2.2), p. 163): the
reduction `localFourierConcentrationReduction` applied to the proofs of its five input
statements.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Laumon, Proposition (2.4.2.2)** (printed p. 163). For a nontrivial additive character `ψ`
there is a local system `S` such that, for every phase `φ` and every lisse `V` on the punctured
trait, the unshifted local vanishing cycles restrict to zero off the closed pair and have no
cohomology outside degree one, and their stalk with the action `localFourierStalkAction` of `S`
is a continuous finite-model representation (`IsContinuousFiniteModelStalk`). -/
theorem localFourierConcentration : LocalFourierConcentrationStatement.{u} :=
  localFourierConcentrationReduction localFourierChartComparison_proof
    fourierFiniteVanishingCycles fourierInfinityStationaryPhase adicNearbyVanishingStalk
    localFourierRepresentative

end Langlands.Henniart.Laumon
