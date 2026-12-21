import Langlands.Endoscopy.Weighted.InversionSummands

/-! # The regular identity for the inversion twist -/

namespace Langlands.Endoscopy.Weighted
open Inversion MeasureTheory QuotientIntegration

universe u

/-- The regular group formula with component divisor for the split torus with inversion. -/
def InversionRegularStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [MeasurableSpace Fˣ] [BorelSpace Fˣ]
    [MeasurableSpace (LeftQuotient (⊥ : Subgroup Fˣ))]
    [BorelSpace (LeftQuotient (⊥ : Subgroup Fˣ))]
    (hp : 2 < ringChar (LocalField.ResidueField F)),
    letI := classFintype F hp
    ∀ (D : Representatives F) (Δ : NormalizedFactor F),
      (summands F D Δ).endoscopic = (summands F D Δ).transferred ∧
      (summands F D Δ).transferred = 1

end Langlands.Endoscopy.Weighted
