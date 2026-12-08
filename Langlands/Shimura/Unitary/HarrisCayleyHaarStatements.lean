import Langlands.Shimura.Unitary.HarrisCayleyProductHaar

/-! # Measure hypotheses for Haar restriction and Cayley integration -/

open MeasureTheory

set_option autoImplicit false

namespace Langlands.Analysis

variable {G : Type*} [Group G] [MeasurableSpace G]

/-- Local uniqueness of the restricted measure on a measurable group. -/
abbrev HaarRestrictionUniquenessMeasurableStatement
    [MeasurableMul₂ G] [MeasurableInv G] : Prop :=
  HaarRestrictionUniquenessStatement (G := G)

theorem haarRestrictionUniquenessMeasurable [MeasurableMul₂ G] [MeasurableInv G] :
    HaarRestrictionUniquenessMeasurableStatement (G := G) :=
  haarRestrictionUniqueness

end Langlands.Analysis

namespace Langlands.Shimura

variable {r : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  [MeasurableSpace (HarrisUnitaryGroup (r + 1) I d)]

local notation "G" => HarrisUnitaryGroup (r + 1) I d

/-- Haar integration in an identity-centered Cayley chart on the Borel group. -/
abbrev HarrisCayleyBorelHaarMeasureStatement [BorelSpace G] : Prop :=
  HarrisCayleyHaarMeasureStatement (r := r) (I := I) (d := d)

theorem harrisCayleyBorelHaarMeasure [BorelSpace G] :
    HarrisCayleyBorelHaarMeasureStatement (r := r) (I := I) (d := d) :=
  harrisCayleyHaarMeasure

variable {E : Type*} [MeasureSpace E]

/-- Product integration in translated Cayley charts for a Borel group and a
σ-finite second factor. -/
abbrev HarrisCayleyBorelProductHaarStatement [BorelSpace G]
    [SigmaFinite (volume : Measure E)] : Prop :=
  HarrisCayleyProductHaarStatement (r := r) (I := I) (d := d) (E := E)

theorem harrisCayleyBorelProductHaar [BorelSpace G] [SigmaFinite (volume : Measure E)] :
    HarrisCayleyBorelProductHaarStatement (r := r) (I := I) (d := d) (E := E) :=
  harrisCayleyProductHaar

end Langlands.Shimura
