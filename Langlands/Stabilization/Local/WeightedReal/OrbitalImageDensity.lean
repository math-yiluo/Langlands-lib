import Langlands.Stabilization.Local.WeightedReal.OrbitalDensity

/-! # Densities from finite sums of weighted images -/

noncomputable section

open Langlands.Analysis MeasureTheory
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Pass from a comparison of the unweighted measures on each compact to one
locally integrable density for a linear functional on all smooth compact tests. -/
def OrbitalImageDensityStatement
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace V X] [IsManifold 𝓘(ℝ, V) ∞ X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [SigmaFinite μ] (J : ManifoldTestFunction 𝓘(ℝ, V) X → ℂ) : Prop :=
  IsLinearMap ℂ J →
  (∀ K : Set X, IsCompact K →
    ∃ (ι : Type) (_ : Fintype ι) (Y : ι → Type) (_ : ∀ i, MeasurableSpace (Y i))
      (ν : ∀ i, Measure (Y i)) (p : ∀ i, Y i → X) (w : ∀ i, Y i → ℂ),
      (∀ i, Measurable (p i) ∧ (ν i).map (p i) ≪ μ ∧ Integrable (w i) (ν i)) ∧
      ∀ f : ManifoldTestFunction 𝓘(ℝ, V) X, tsupport f.val ⊆ K →
        J f = ∑ i, ∫ y, w i y * f.val (p i y) ∂ν i) →
  ∃ v : X → ℂ, (∀ K : Set X, IsCompact K → IntegrableOn v K μ) ∧
    ∀ f : ManifoldTestFunction 𝓘(ℝ, V) X,
      Integrable (fun x => v x * f.val x) μ ∧ J f = ∫ x, v x * f.val x ∂μ

#check OrbitalImageDensityStatement

end Langlands.Stabilization.Local.WeightedReal
