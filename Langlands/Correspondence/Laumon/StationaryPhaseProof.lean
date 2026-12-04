import Langlands.Correspondence.Laumon.StationaryPhaseReduction
import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityProof
import Langlands.Correspondence.Laumon.VanishingCyclesTriangleProof

/-!
# Stationary phase at Fourier infinity

Laumon (1987), Proposition (2.3.3.1): the generic monodromy at `∞′` of the Fourier transform
is the product of the stalks of the vanishing cycles of the kernel at the singular points and
at infinity, compatibly with the arithmetic Galois action and with morphisms of inputs, and for
a perverse input these stalks are concentrated in degree `−1`.

The reduction `fourierInfinityStationaryPhase_of_chart_inputs` derives
`FourierInfinityStationaryPhaseStatement` from chart acyclicity at infinity and the
vanishing-cycles triangle statement. The two inputs are the theorems
`infiniteFourierChartAcyclicity` and `vanishingCyclesTriangle`.
-/

universe u

namespace Langlands.Henniart.Laumon

/-- **Stationary phase at Fourier infinity** (Laumon 1987, Proposition (2.3.3.1);
SGA 7 XIII (2.1.7.1)). -/
theorem fourierInfinityStationaryPhase : FourierInfinityStationaryPhaseStatement.{u} :=
  fourierInfinityStationaryPhase_of_chart_inputs infiniteFourierChartAcyclicity
    vanishingCyclesTriangle

end Langlands.Henniart.Laumon
