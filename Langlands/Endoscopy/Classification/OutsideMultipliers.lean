import Langlands.Endoscopy.Classification.OutsideTrace

/-! # Approximating kernels at the complementary places -/

noncomputable section
open MeasureTheory
namespace Langlands.Endoscopy.Classification

/-- A positive seed and pointwise real multipliers. Only points in the compact
support of the seed outside the fixed subgroup need to be separated from one. -/
def OutsideSpace.SeparatesOff {Y : Type} [Group Y] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} (S : OutsideSpace μ) (K : Subgroup Y) : Prop :=
  ∃ h : Y → ℝ, Continuous h ∧ HasCompactSupport h ∧ (∀ y, 0 ≤ h y) ∧ 0 < h 1 ∧
    (fun y => (h y : ℂ)) ∈ S.roots ∧
    ∀ y ∈ tsupport h, y ∉ K → ∃ u : Y → ℝ, Continuous u ∧ u y ≠ u 1 ∧
      ∀ f ∈ S.roots, (fun z => (u z : ℂ) * f z) ∈ S.roots

/-- The multiplier criterion suffices for root approximation even with a
fixed finite-place level and restricted types at infinity. -/
def OutsideMultipliersStatement : Prop :=
  ∀ {Y : Type} [Group Y] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {μ : Measure Y} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (S : OutsideSpace μ) (K : Subgroup Y), S.SeparatesOff K → S.Approximates K

end Langlands.Endoscopy.Classification
