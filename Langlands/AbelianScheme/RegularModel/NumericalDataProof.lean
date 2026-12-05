import Langlands.AbelianScheme.RegularModel.ModelComponentEuler
import Langlands.AbelianScheme.RegularModel.NumericalDataConstruction
import Langlands.AbelianScheme.RegularModel.NoMinusOneComponent

/-! # The numerical type of the closed fibre of a regular model: proof -/

universe u

namespace Langlands.AbelianScheme

/-- The numerical type of a regular proper model has the generic genus.
The exceptional-curve exclusion makes it minimal for a minimal model. -/
theorem regularModelNumericalData_of_noMinusOneComponent
    (hEx : MinimalRegularModelNoMinusOneComponentStatement.{u}) :
    RegularModelNumericalDataStatement.{u} := by
  intro R K _ _ _ _ _ _ C X c x i hc hmodel
  obtain ⟨D, hpoint⟩ := exists_regularModelNumericalData c x i hc hmodel
  exact ⟨D, numericalData_hasGenus c x i hc hmodel D,
    fun hmin ↦ numericalData_isMinimal_of_noMinusOneComponent hEx c x i hc hmin D, hpoint⟩

/-- The numerical type of the closed fibre of a regular proper model, minimal when the
model is minimal by `minimalRegularModelNoMinusOneComponent`. -/
theorem regularModelNumericalData : RegularModelNumericalDataStatement.{u} :=
  regularModelNumericalData_of_noMinusOneComponent minimalRegularModelNoMinusOneComponent

end Langlands.AbelianScheme
