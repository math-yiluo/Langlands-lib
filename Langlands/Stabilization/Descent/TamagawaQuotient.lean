import Langlands.Stabilization.Descent.TamagawaVolume
import Mathlib.MeasureTheory.Group.FundamentalDomain

/-! # Counting fibres with the quotient measure of VII.7.12 -/

namespace Langlands.Stabilization.Descent

open MeasureTheory Set

universe u v

/-- Quotient measure on the open image with counting on the kernel,
including the contribution of the finite cokernel to total volume. -/
def TamagawaQuotientStatement : Prop :=
  ∀ (A : Type u) (T : Type v) [CommGroup A] [CommGroup T]
    [MeasurableSpace A] [MeasurableSpace T] [MeasurableMul A] [MeasurableMul T]
    (g : A →* T) [Countable g.ker] [g.range.FiniteIndex]
    (μ : Measure A) [μ.IsMulLeftInvariant] (ν : Measure T) [ν.IsMulLeftInvariant]
    [IsFiniteMeasure ν] (D : Set A), Measurable g → MeasurableSet (g.range : Set T) →
    IsFundamentalDomain g.ker D μ →
    Measure.map g (μ.restrict D) = ν.restrict (g.range : Set T) →
    (∀ D' : Set A, IsFundamentalDomain g.ker D' μ →
      Measure.map g (μ.restrict D') = ν.restrict (g.range : Set T)) ∧
    (g.range.index : ℝ) * μ.real D = ν.real univ ∧
    ∀ K : Subgroup A, MeasurableSet (K : Set A) → μ (K : Set A) ≠ ⊤ →
      MeasurableSet (K.map g : Set T) →
      μ.real (K : Set A) = ∫ t, (Nat.card {a : K // g a.val = t} : ℝ) ∂ν

end Langlands.Stabilization.Descent
