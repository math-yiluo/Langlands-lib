import Langlands.HarmonicAnalysis.SchwartzBruhatProduct
import Langlands.HarmonicAnalysis.UnitConjugation.LatticeTests
import Mathlib.Topology.Maps.Proper.Basic

/-! # Parabolic test integrals and their common periods -/

namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis MeasureTheory
open scoped Topology
universe u v

/-- For any fixed source period, one target period works for all parameters. -/
def UniformTestPeriods {V Y : Type u} [AddCommGroup V] [TopologicalSpace V]
    [AddCommGroup Y] [TopologicalSpace Y] {H : Type v}
    (T : H → SchwartzBruhat V →ₗ[ℂ] SchwartzBruhat Y) : Prop :=
  ∀ L : AddSubgroup V, IsOpen (L : Set V) →
    ∃ M : AddSubgroup Y, IsOpen (M : Set Y) ∧
      ∀ x f, f ∈ latticeInvariantTests L → T x f ∈ latticeInvariantTests M

/-- The integral defining the parabolic tests of III.3(f), with `s k` acting
by the inverse adjoint action and `c` including the parabolic Lie algebra. -/
def ParabolicTestStatement : Prop :=
  ∀ {V Y K N : Type u} [AddCommGroup V] [TopologicalSpace V] [T2Space V]
    [AddCommGroup Y] [TopologicalSpace Y] [T2Space Y] [IsTopologicalAddGroup Y]
    [TopologicalSpace K] [CompactSpace K] [T2Space K]
    [AddCommGroup N] [TopologicalSpace N] [T2Space N]
    [MeasurableSpace (K × N)] [OpensMeasurableSpace (K × N)]
    (μ : Measure (K × N)) [IsFiniteMeasureOnCompacts μ]
    (c : Y × N →+ V), Topology.IsClosedEmbedding c →
    ∀ s : K → V ≃+ V, Continuous (fun p : K × V => s p.1 p.2) →
      Continuous (fun p : K × V => (s p.1).symm p.2) →
    ∀ {H : Type v} (w : H → K → ℂ), (∀ x, IsLocallyConstant (w x)) →
    ∃ T : H → SchwartzBruhat V →ₗ[ℂ] SchwartzBruhat Y,
      UniformTestPeriods T ∧
      ∀ x f y, Integrable (fun p : K × N => f (s p.1 (c (y, p.2))) * w x p.1) μ ∧
        T x f y = ∫ p : K × N, f (s p.1 (c (y, p.2))) * w x p.1 ∂μ

end Langlands.Endoscopy.LieTrace
