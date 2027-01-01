import Langlands.Stabilization.Geometric.OrbitalMeasureExpansion
import Langlands.Stabilization.Geometric.RegularPlaceTransport

/-! # Iwasawa coordinates for orbital measures with two Haar scale factors -/

noncomputable section
open Langlands.TraceFormula Langlands.QuotientIntegration MeasureTheory
open scoped Classical NNReal ENNReal
set_option autoImplicit false

universe u
namespace Langlands.Stabilization.Geometric
open OrbitalLift

/-- Transfer of a product formula for the ambient measures to the orbital
images. The centralizer measures need only agree up to a known factor
after pushforward to the ambient group. -/
def OrbitalIwasawaStatement : Prop :=
  ∀ {M G X : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [MeasurableSpace X] (j : M →* G) (t : X → G), Continuous j → Measurable t →
    ∀ (x : M) (m : QuotientMeasure x) (n : QuotientMeasure (j x))
      (dm : Measure M) [IsFiniteMeasureOnCompacts dm] (dg : Measure G) [IsFiniteMeasureOnCompacts dg]
      (σ : Measure M) (τ : Measure G) (ρ : Measure X) [SFinite ρ] (a b : ℝ≥0),
      WithImage m dm σ → WithImage n dg τ →
      (dm.prod ρ).map (fun p => j p.1 * t p.2) = (a : ℝ≥0∞) • dg →
      σ.map j = (b : ℝ≥0∞) • τ →
      (b : ℝ≥0∞) • (m.image.prod ρ).map (fun p => (t p.2)⁻¹ * j p.1 * t p.2) =
        (a : ℝ≥0∞) • n.image

end Langlands.Stabilization.Geometric
