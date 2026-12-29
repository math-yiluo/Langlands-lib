import Langlands.Endoscopy.TransferFactor.WeilInnerFormCharZero
import Langlands.Endoscopy.TransferFactor.WeilInnerDual

/-! # The inner-form relative factor is independent of choices -/

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad, Theorem 3.7.A for the relative factor of an inner form. -/
theorem innerFormRelativeFactorIndependenceCharZero :
    InnerFormRelativeFactorIndependenceCharZeroStatement.{u} := by
  intro F K _ _ _ _ _ _ _ _ W _ _ L aL D q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v ψ u u' hd _ γH γH' γG γG' r r' hreg hreg' hr hr'
  exact Inner.independence v hd hreg hreg' hr hr'

end Langlands.Endoscopy.TransferFactor.Weil
