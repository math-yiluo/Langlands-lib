import Langlands.Shimura.Unitary.HarrisCartanCoordinateIntegration

/-! # Image bounds in Harris Cayley coordinates with Borel and Haar hypotheses -/

open MeasureTheory

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I} {E : Type*}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]
  [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]

abbrev HarrisCayleyGlobalImageBoundBorelStatement [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [BorelSpace (HarrisUnitaryGroup (r + 1) I d)] : Prop :=
  HarrisCayleyGlobalImageBoundStatement (r := r) (I := I) (d := d) (E := E)

abbrev HarrisCartanCoordinateIntegrationBorelStatement [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure (volume : Measure E)] [BorelSpace (HarrisUnitaryGroup (r + 1) I d)] : Prop :=
  HarrisCartanCoordinateIntegrationStatement (r := r) (I := I) (d := d) (E := E)

end Langlands.Shimura
