import Langlands.Endoscopy.Generic.TwistedSubmersion
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Local product coordinates for fiber volumes -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory

universe u v w

/-- Local product coordinates with the prescribed action along the fibers
and constant density on compact open sets. -/
def FiberCharts {X Y H : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [Group H] [TopologicalSpace H] [MeasurableSpace H]
    (α : Measure X) (μ : Measure Y) (ν : Measure H) (D : Set X)
    (p : X → Y) (a : X → H → X) (δ : ℝ) : Prop :=
  ∀ x ∈ D, ∃ e : OpenPartialHomeomorph X (Y × H), x ∈ e.source ∧ e.source ⊆ D ∧
    (∀ z ∈ e.source, (e z).1 = p z) ∧
    (∀ z ∈ e.source, ∀ z' ∈ e.source, ∀ j, a z j = z' ↔ e z' = ((e z).1, (e z).2 * j)) ∧
    ∀ W : Set X, IsClopen W → IsCompact W → W ⊆ e.source →
      δ * α.real W = (μ.prod ν).real (e '' W)

/-- Product charts give the compact open partition and volume formula. -/
def FiberChartsStatement : Prop :=
  ∀ {X : Type u} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [MeasurableSpace X]
    {Y : Type v} [TopologicalSpace Y] [T2Space Y] [LocallyCompactSpace Y]
    [TotallyDisconnectedSpace Y] [MeasurableSpace Y]
    {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
    [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SecondCountableTopology H]
    [MeasurableSpace H] [BorelSpace H]
    (α : Measure X) (μ : Measure Y) (ν : Measure H) [ν.IsHaarMeasure] (D : Set X)
    (p : X → Y) (a : X → H → X) (δ : ℝ),
    FiberCharts α μ ν D p a δ → FiberVolumes α μ ν D p a δ

end Langlands.Endoscopy.Generic
