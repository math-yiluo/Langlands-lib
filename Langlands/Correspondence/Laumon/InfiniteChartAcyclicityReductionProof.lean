import Langlands.Correspondence.Laumon.InfiniteChartAcyclicityInputs
import Langlands.Correspondence.Laumon.InfiniteKernelSpecialRestriction

/-!
# Reduction of the acyclicity statement at infinity to its inputs

This file proves `Langlands.Henniart.Laumon.InfiniteFourierChartAcyclicityReductionStatement`:
the torsion acyclicity and the vanishing over the lisse locus give the first and the third part
of `InfiniteFourierChartAcyclicityStatement`, and
`Langlands.Henniart.Laumon.isZero_infiniteFourierChartKernel_special` gives the second.
-/

noncomputable section

universe u

namespace Langlands.Henniart.Laumon

/-- **`InfiniteFourierChartAcyclicityStatement` from its two inputs.** -/
theorem infiniteFourierChartAcyclicity_of_inputs :
    InfiniteFourierChartAcyclicityReductionStatement.{u} :=
  fun hTorsion hLisse k _ _ ↦
    ⟨hTorsion k, fun ℓ _ _ ψ hψ K ↦
      ⟨isZero_infiniteFourierChartKernel_special ℓ ψ K, fun U hU ↦ hLisse k ℓ ψ hψ K U hU⟩⟩

end Langlands.Henniart.Laumon
