import Langlands.Endoscopy.TransferFactor.WeilRelativeSteps

/-! # The change of `a`-data for `Δ_I`, from the change of its values (`Weil` data)

This module proves `Weil.DeltaIADataChangeFromValueStatement`: the value `deltaI` for the old
`a`-data is a value of `Δ_I`, the change of values moves it to a value for the new `a`-data, and
the uniqueness of the value identifies that value with `deltaI` for the new `a`-data. The proof
uses the hypothesis `Weil.IsQuasiSplitTransferData` only by passing it to the two hypotheses.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil

universe u

/-- Langlands–Shelstad Lemma 3.2.C from the change of the values of `Δ_I` and the uniqueness of
the value, for the data `Weil.IsQuasiSplitTransferData`. -/
theorem deltaIADataChangeFromValue : Weil.DeltaIADataChangeFromValueStatement.{u} := by
  unfold Weil.DeltaIADataChangeFromValueStatement Weil.DeltaIADataChangeStatement
  intro hEq hVal F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hdata γH γG c aData hreg hc hc'
  have h₀ := isDeltaIValue_deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData
    c.sT hc.deltaI
  have h₁ := hVal F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c aData hreg
    hc hc' _ h₀
  exact hEq F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
    { c with aData := aData } hreg hc' _ h₁

end Langlands.Endoscopy.TransferFactor.Weil
