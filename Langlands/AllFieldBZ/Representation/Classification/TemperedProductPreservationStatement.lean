import Langlands.AllFieldBZ.Representation.Induction.BlockFactors
import Langlands.Representation.Classification.Tempered

/-! # Preservation of analytic temperedness under normalized products -/

namespace Langlands.AllFieldBZ.Classification

open MeasureTheory

/-- The temperedness conclusion after Kudla's (2.2.2) for the normalized
product of irreducible tempered factors of positive total rank. -/
def TemperedProductPreservationStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (n : ℕ), 0 < n → ∀ (B : GeneralLinear.BlockShape n)
    (V : Fin B.length → Type) [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (σ : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i)),
    let T : (LocalFieldPackage.ofField F).TopologicalData := LocalFieldData.ofInstances F
    (∀ i, (σ i).IsIrreducible ∧
      let G := GeneralLinear (B.size i) F
      letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
      ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
        IsTemperedModCenter (σ i) μ) →
    let G := GeneralLinear n F
    letI : MeasurableSpace (G ⧸ Subgroup.center G) := borel _
    ∀ (μ : Measure (G ⧸ Subgroup.center G)) [μ.IsHaarMeasure],
      IsTemperedModCenter (G := GeneralLinear n F) (T.normalizedProductInduced B σ) μ

end Langlands.AllFieldBZ.Classification
