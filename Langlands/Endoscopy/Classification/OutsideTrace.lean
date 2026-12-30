import Langlands.Endoscopy.Classification.OutsideRoot
import Langlands.Endoscopy.GlobalPacket.Exhaustion.LocalAction

/-! # Detecting an unsigned sum of outside traces by a single square -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals
namespace Langlands.Endoscopy.Classification
open GlobalPacket.Exhaustion
universe h j

/-- Enough roots near a subgroup that fixes a chosen vector. The approximating
roots themselves need not be positive or supported inside the neighbourhood. -/
def OutsideSpace.Approximates {Y : Type} [Group Y] [TopologicalSpace Y] [MeasurableSpace Y]
    {μ : Measure Y} (S : OutsideSpace μ) (K : Subgroup Y) : Prop :=
  ∀ U : Set Y, IsOpen U → (K : Set Y) ⊆ U →
    ∃ (f : S.roots) (g : Y → ℝ), Integrable g μ ∧ (∀ y, 0 ≤ g y) ∧
      (∫ y, g y ∂μ) = 1 ∧ Function.support g ⊆ U ∧
      (∫ y, ‖f.val y - (g y : ℂ)‖ ∂μ) < 1 / 2

/-- A finite unsigned sum of unitary complementary characters with one
spherical vector has nonzero restriction to the span of products. -/
def OutsideTraceStatement : Prop :=
  ∀ {Y : Type} [Group Y] [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    [SecondCountableTopology Y] [MeasurableMul₂ Y] [MeasurableInv Y]
    {μ : Measure Y} [SFinite μ] [μ.IsMulLeftInvariant] [μ.IsInvInvariant]
    (S : OutsideSpace μ) (K : Subgroup Y) (Λ : S.tests →ₗ[ℂ] ℂ)
    {J : Type j} [Fintype J] (R : J → LocalAction.{h} Y) (j₀ : J) (d : ℂ),
    d ≠ 0 → S.Approximates K → (∀ k ∈ K, (R j₀).ρ k (R j₀).unit = (R j₀).unit) →
    (∀ (i : J) (f : S.roots), IsTraceClass ((R i).act μ f.val)) →
    (∀ s ∈ S.products, Λ s = d * ∑ i, operatorTrace ((R i).act μ s.val)) →
    ∃ s ∈ S.products, Λ s ≠ 0

end Langlands.Endoscopy.Classification
