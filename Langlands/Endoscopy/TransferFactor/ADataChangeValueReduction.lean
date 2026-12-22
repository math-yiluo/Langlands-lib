import Langlands.Endoscopy.TransferFactor.ADataChangeValue

/-! # The change of `a`-data for `Δ_I`, from the change of its values

This module proves `DeltaIADataChangeFromValueStatement`: the value `deltaI` for the old `a`-data
is a value of `Δ_I`, the change of values moves it to a value for the new `a`-data, and the
uniqueness of the value identifies that value with `deltaI` for the new `a`-data.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

/-- Langlands–Shelstad Lemma 3.2.C from the change of the values of `Δ_I` and the uniqueness of
the value. -/
theorem deltaIADataChangeFromValue : DeltaIADataChangeFromValueStatement.{u} := by
  unfold DeltaIADataChangeFromValueStatement DeltaIADataChangeStatement
  intro hEq hVal F K _ _ _ _ _ _ _ W _ _ L aL D q G H _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH s₀ sH
    hdata γH γG c aData hreg hc hc'
  have h₀ := isDeltaIValue_deltaI F K (choiceWithTorus a₀ c.inclusion c.isMaximal) dsc c.aData
    c.sT hc.deltaI
  have h₁ := hVal F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG c aData hreg
    hc hc' _ h₀
  exact hEq F K W L aL D q G H a₀ dsc dG dH ℓ pair art jH s₀ sH hdata γH γG
    { c with aData := aData } hreg hc' _ h₁

end Langlands.Endoscopy.TransferFactor
