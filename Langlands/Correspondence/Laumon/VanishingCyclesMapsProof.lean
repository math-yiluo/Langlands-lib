import Langlands.Correspondence.Laumon.ChartConeCoefficientLaws
import Langlands.Correspondence.Laumon.StrictTraitGenericWeaklyEtaleProof
import Langlands.Correspondence.Laumon.VanishingCyclesMapsReduction

/-!
# Maps on the chosen vanishing cycles of strict charts
-/

universe u

namespace Langlands.Henniart.Laumon

/-- The specialization of every strict chart has functorial cones with the arithmetic action
and compatible coefficient comparisons. -/
theorem vanishingCyclesFunctorialCone : VanishingCyclesFunctorialConeStatement.{u} := by
  intro k _ A _ ι X f
  let h := strictTraitGenericPointsWeaklyEtale.{u}
  let S := chartConeSystem (ι := ι) f h (fun a _ K => chartConeCoefficient f h a K)
  exact ⟨S, chartConeSystem_isEquivariant f h _, chartConeSystem_isCoefficientCompatible f h⟩

/-- The maps on the chosen vanishing cycles of a strict chart, with functoriality, arithmetic
action and coefficient comparisons. -/
theorem vanishingCyclesMaps : VanishingCyclesMapsStatement.{u} :=
  vanishingCyclesMapsReduction vanishingCyclesFunctorialCone

end Langlands.Henniart.Laumon
