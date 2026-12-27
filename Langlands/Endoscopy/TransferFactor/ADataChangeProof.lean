import Langlands.Endoscopy.TransferFactor.ADataChangeReduction
import Langlands.Endoscopy.TransferFactor.ADataChangeValueProof
import Langlands.Endoscopy.TransferFactor.ADataChangeValueReduction
import Langlands.Endoscopy.TransferFactor.WeilDeltaIComparison

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- The `a`-data calculation specialized to `RelativeSteps`. The correspondence
conditions in `IsQuasiSplitTransferData` are inconsistent. The calculation
uses only reductivity of `G` from these fixed data. -/
theorem deltaZeroADataChange_of_isQuasiSplitTransferData :
    DeltaZeroADataChangeStatement.{u} := by
  refine deltaZeroADataChangeReduction
    (deltaIADataChangeFromValue ?_ deltaIValueADataChange)
  intro F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art
    jH s₀ sH hdata γH γG c _ hc v hv
  let a := choiceWithTorus a₀ c.inclusion c.isMaximal
  exact IsDeltaIValue.unique_of_rootDatum a dsc c.rootDatum hdata.reductive hc.rootDatum
    (isDeltaIValue_deltaI F K a dsc c.aData c.sT ⟨v, hv⟩) hv

end Langlands.Endoscopy.TransferFactor
