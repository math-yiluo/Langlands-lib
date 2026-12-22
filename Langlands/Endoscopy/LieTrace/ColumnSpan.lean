import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.HarmonicAnalysis.UnitConjugation.LatticeTests
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # The image of orbital evaluations from regular Fourier columns -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis MeasureTheory Filter
open scoped Topology

universe u v

/-- Howe finiteness on the given set of rows for each open period subgroup. -/
def HoweFinite {V : Type u} [AddCommGroup V] [TopologicalSpace V] {I : Type v}
    (Q : I → Module.Dual ℂ (SchwartzBruhat V)) : Prop :=
  ∀ L : AddSubgroup V, IsOpen (L : Set V) →
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun i =>
      (Q i).comp (latticeInvariantTests L).subtype))

/-- The transforms of tests with a common compact support bound have a common
open period subgroup. -/
def CommonPeriods {V : Type u} [AddCommGroup V] [TopologicalSpace V]
    (T : Module.End ℂ (SchwartzBruhat V)) : Prop :=
  ∀ K : Set V, IsCompact K → ∃ L : AddSubgroup V, IsOpen (L : Set V) ∧
    ∀ f ∈ SchwartzBruhat.supportedIn K, T f ∈ latticeInvariantTests L

/-- A density for each transformed distribution, locally constant in the frequency
variable on the specified conull locus. All integrals converge absolutely. -/
def KernelExpansion {V : Type u} [TopologicalSpace V] [MeasurableSpace V] {I : Type v}
    (μ : Measure V) (R : Set V) (T : Module.End ℂ (SchwartzBruhat V))
    (Q : I → Module.Dual ℂ (SchwartzBruhat V)) (k : V → I → ℂ) : Prop :=
  (∀ᵐ z ∂μ, z ∈ R) ∧
  (∀ z ∈ R, ∀ i, ∀ᶠ y in 𝓝 z, k y i = k z i) ∧
  ∀ f : SchwartzBruhat V, ∀ i, Integrable (fun z => f z * k z i) μ ∧
    Q i (T f) = ∫ z, f z * k z i ∂μ

/-- The full simultaneous image equals the algebraic span of regular columns.
The row index can be infinite. -/
def ColumnSpanStatement : Prop :=
  ∀ {V : Type u} [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    [LocallyCompactSpace V] [TotallyDisconnectedSpace V] [MeasurableSpace V] [BorelSpace V]
    {I : Type v} (μ : Measure V) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (R : Set V) (T : Module.End ℂ (SchwartzBruhat V))
    (Q : I → Module.Dual ℂ (SchwartzBruhat V)) (k : V → I → ℂ),
    Function.Surjective T → CommonPeriods T → HoweFinite Q → KernelExpansion μ R T Q k →
      LinearMap.range (LinearMap.pi Q) = Submodule.span ℂ (k '' R)

end Langlands.Endoscopy.LieTrace
