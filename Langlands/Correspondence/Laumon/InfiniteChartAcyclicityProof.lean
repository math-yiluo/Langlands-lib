import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityReductionProof
import Langlands.Correspondence.Laumon.InfiniteChartLisseVanishingProof
import Langlands.Correspondence.Laumon.InfiniteTorsionAcyclicityProof

/-!
# Local acyclicity and vanishing cycles on the Fourier chart at infinity

The torsion local acyclicity, the vanishing of the special restriction and the
vanishing cycles over the lisse locus give the three assertions of
`InfiniteFourierChartAcyclicityStatement`.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

/-- The torsion local acyclicity and the two vanishing assertions for the Fourier kernel
at the target point at infinity. -/
theorem infiniteFourierChartAcyclicity : InfiniteFourierChartAcyclicityStatement.{u} :=
  infiniteFourierChartAcyclicity_of_inputs infiniteFourierTorsionAcyclicity
    infiniteFourierLisseVanishing

end Langlands.Henniart.Laumon
