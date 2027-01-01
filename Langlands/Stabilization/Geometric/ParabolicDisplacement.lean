import Langlands.Stabilization.Geometric.OrbitalIwasawa
import Langlands.Stabilization.Geometric.RadicalDisplacement

/-! # Parabolic image measure in terms of the radical displacement -/

noncomputable section
open MeasureTheory Langlands.QuotientIntegration
open scoped NNReal ENNReal
set_option autoImplicit false
universe u
namespace Langlands.Stabilization.Geometric
open OrbitalLift

/-- The ambient scale and the displacement volume enter the induced
measure with the same sign in the exponent. The included centralizer
measure contributes the factor on the other side. -/
def ParabolicDisplacementStatement : Prop :=
  OrbitalIwasawaStatement.{u} → RadicalDisplacementStatement.{u} →
  ∀ {M G U K : Type u} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [MeasurableSpace M] [BorelSpace M]
    [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    [Group U] [TopologicalSpace U] [IsTopologicalGroup U]
    [T2Space U] [LocallyCompactSpace U] [SecondCountableTopology U] [MeasurableSpace U] [BorelSpace U]
    [MeasurableSpace K] (j : M →* G) (i : U →* G) (k : K → G),
    Continuous j → Measurable i → Measurable k →
    (∀ h : M, ∃ β : U ≃ₜ* U, ∀ u, i (β u) = (j h)⁻¹ * i u * j h) →
    ∀ (x : M) (m : QuotientMeasure x) (n : QuotientMeasure (j x))
      (dm : Measure M) [IsFiniteMeasureOnCompacts dm] (dg : Measure G) [IsFiniteMeasureOnCompacts dg]
      (σ : Measure M) (τ : Measure G) (du : Measure U) [du.IsHaarMeasure] (dk : Measure K) [SFinite dk]
      (α : U ≃ₜ* U) (J a b : ℝ≥0),
      WithImage m dm σ → WithImage n dg τ →
      (dm.prod (du.prod dk)).map (fun p => j p.1 * (i p.2.1 * k p.2.2)) = (a : ℝ≥0∞) • dg →
      σ.map j = (b : ℝ≥0∞) • τ →
      (∀ u, i (α u) = (j x)⁻¹ * i u * j x) → DisplacementVolume α J →
      (b : ℝ≥0∞) • ((m.image.prod du).prod dk).map
        (fun p => (k p.2)⁻¹ * (j p.1.1 * i p.1.2) * k p.2) =
      ((J : ℝ≥0∞) * (a : ℝ≥0∞)) • n.image

end Langlands.Stabilization.Geometric
