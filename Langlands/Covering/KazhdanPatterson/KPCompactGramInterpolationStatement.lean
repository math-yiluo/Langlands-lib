import Langlands.Analysis.L2BochnerRepresentative
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Measure.Haar.Basic

noncomputable section
set_option autoImplicit false
open MeasureTheory MeasureTheory.Measure
open scoped ComplexConjugate
namespace Langlands.KazhdanPatterson

/-- Simultaneous exact preservation of finitely many mixed pairings by
compact averages with finite translate spans. -/
def KPCompactGramInterpolationStatement : Prop :=
  ∀ (K : Type) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [T2Space K]
    [CompactSpace K] [SecondCountableTopology K] [MeasurableSpace K] [BorelSpace K]
    (m : Measure K) [m.IsHaarMeasure] [IsProbabilityMeasure m]
    (X : Type) [TopologicalSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [IsFiniteMeasure μ] [μ.InnerRegularCompactLTTop]
    (r : K → X → X), Continuous (Function.uncurry r) → (∀ x, r 1 x = x) →
    (∀ k, MeasurePreserving (r k) μ μ) →
    ∀ (I : Type) [Finite I] (f g : I → X → ℂ),
    (∀ i, MemLp (f i) 2 μ) → (∀ i, MemLp (g i) 2 μ) →
    let average := fun (w : C(K, ℂ)) (h : X → ℂ) x => ∫ k, w k * h (r k x) ∂m
    let finite := fun w : C(K, ℂ) =>
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun k : K => fun t => w (k⁻¹ * t)))
    ∃ a b : C(K, ℂ), finite a ∧ finite b ∧ ∀ i,
      (∫ x, average a (f i) x * conj (average b (g i) x) ∂μ) = ∫ x, f i x * conj (g i x) ∂μ

end Langlands.KazhdanPatterson
