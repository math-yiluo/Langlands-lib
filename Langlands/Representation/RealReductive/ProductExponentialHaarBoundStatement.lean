import Langlands.Representation.RealReductive.OrbitDirectionalSmooth
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

open MeasureTheory Set Topology
open scoped ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v

/-- Products of exponentials furnish local parametrizations with a uniform
upper bound for Haar measure after arbitrary left translations. -/
def ProductExponentialHaarBoundStatement
    {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    [TopologicalSpace A] [IsModuleTopology ℝ A]
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (R : RealReductiveGroup A G) [MeasurableSpace G] [BorelSpace G] : Prop :=
  ∀ (μ : Measure G), μ.IsHaarMeasure →
  ∀ (m : ℕ) (b : Module.Basis (Fin m) ℝ R.lieAlgebra),
    ∃ K : ℝ, 0 < K ∧ ∀ x : G,
      let φ := fun t => x * R.prodExpG b t
      Continuous φ ∧ φ 0 = x ∧ (∀ U ∈ 𝓝 0, φ '' U ∈ 𝓝 x) ∧
      ∃ V ∈ 𝓝 0, ∀ T ⊆ V, MeasurableSet T → μ (φ '' T) ≤ ENNReal.ofReal K * volume T

end Langlands.RealReductive
