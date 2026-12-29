import Langlands.Stabilization.Descent.NonstandardOrbital

/-! # The local change of additive measure on a Lie centralizer -/

noncomputable section

namespace Langlands.Stabilization.Descent.Nonstandard

open Global Langlands.Stabilization.Geometric Local MeasureTheory
open scoped Local NNReal GroupScheme.Lie.FieldLie

/-- The local modulus as a nonnegative scalar for Haar measures. -/
def scaleNorm {F : Type} [Field F] [NumberField F] (v : Place F) (a : AtPlace F v) : ℝ≥0 :=
  Real.toNNReal (modulus v a)

/-- The change of measure used for the Lie centralizer in VI.5.7,
valid on every Lie subspace and for any nonzero local scalar. -/
def NonstandardCentralizerScaleStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (v : Place F) (a : AtPlace F v), a ≠ 0 →
    0 < scaleNorm v a ∧ (scaleNorm v a : ℝ) = modulus v a ∧
    ∀ (A : LocalPin v) (L : Submodule (AtPlace F v) A.lie)
      (μ : Measure L), μ.IsAddHaarMeasure →
        μ.map (fun x : L => a • x) = ((scaleNorm v a ^ Module.finrank (AtPlace F v) L)⁻¹) • μ

end Langlands.Stabilization.Descent.Nonstandard
