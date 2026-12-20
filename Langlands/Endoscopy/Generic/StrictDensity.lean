import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.Topology.OpenPartialHomeomorph.Basic

/-! # Local density from an invertible strict derivative -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open MeasureTheory
open scoped Topology

universe u v w k

/-- The chart transports additive Haar volume near zero to the specified measure. -/
def ChartDensity {E X : Type*} [TopologicalSpace E] [Zero E] [MeasurableSpace E]
    [TopologicalSpace X] [MeasurableSpace X] (μ : Measure E) (α : Measure X)
    (e : OpenPartialHomeomorph E X) : Prop :=
  0 ∈ e.source ∧ ∃ U ∈ 𝓝 (0 : E), ∀ K ⊆ U, IsCompact K → α (e '' K) = μ K

/-- Local change of variables between charts with a common normalization. -/
def StrictDensityStatement : Prop :=
  ∀ {F : Type k} [NontriviallyNormedField F]
    {E : Type u} [NormedAddCommGroup E] [NormedSpace F E] [IsUltrametricDist E] [ProperSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {X : Type v} [TopologicalSpace X] [MeasurableSpace X]
    {Y : Type w} [TopologicalSpace Y] [MeasurableSpace Y]
    (μ : Measure E) [μ.IsAddHaarMeasure] (α : Measure X) (β : Measure Y)
    (e : OpenPartialHomeomorph E X) (t : OpenPartialHomeomorph E Y)
    (f : X → Y) (A : E ≃L[F] E),
    ChartDensity μ α e → ChartDensity μ β t → f (e 0) = t 0 → ContinuousAt f (e 0) →
    HasStrictFDerivAt (fun z => t.symm (f (e z))) (A : E →L[F] E) 0 →
    ∃ d : OpenPartialHomeomorph X Y, e 0 ∈ d.source ∧ Set.EqOn d f d.source ∧
      ∀ K ⊆ d.source, IsCompact K →
        (addEquivAddHaarChar A.toContinuousAddEquiv : ℝ) * α.real K = β.real (d '' K)

end Langlands.Endoscopy.Generic
