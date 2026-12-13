import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesRealizationReductionStatement
import Langlands.Representation.RealReductive.LanglandsClassification.IrreducibleHilbertGlobalization
import Langlands.Representation.RealReductive.LanglandsClassification.StrictExponentSquareIntegrability
import Langlands.Representation.RealReductive.LanglandsClassification.DiscreteSeriesOfSquareIntegrableCoefficientsProof

/-! # Reduction of discrete-series realization to subquotients and asymptotics -/

set_option autoImplicit false
open MeasureTheory

namespace Langlands.RealReductive

universe u v w w'

/-- Globalize, compare exponents on the opposite chamber, then realize the
module inside the square-integrable right regular representation. -/
theorem discreteSeriesRealizationReduction :
    DiscreteSeriesRealizationReductionStatement.{u, v, w, w'} := by
  intro hAsym hsub 𝔸 _ _ _ _ _ G _ _ _ R hR hZ X hirr hadm L hL hstrict
  obtain ⟨π, ρ, dπ, h, hπ, hK, heq⟩ :=
    exists_hilbertGlobalization_of_algebraicSubquotient hsub R hR L hL X hirr
  let := R.t2Space
  let := R.locallyCompactSpace_zeroGroup
  let : MeasurableSpace R.zeroGroup := borel _
  let : BorelSpace R.zeroGroup := ⟨rfl⟩
  let μ : Measure R.zeroGroup := Measure.haar
  have hμ : μ.IsHaarMeasure := by unfold μ; infer_instance
  exact discreteSeriesOfSquareIntegrableCoefficients.{u, v, w, w', v} R hR hZ μ hμ
    X hirr hadm π ρ dπ h heq
    (memLp_coefficient_of_strict_exponents hAsym hR hZ X hirr hadm L hL hstrict h hπ hK heq μ hμ)

end Langlands.RealReductive
