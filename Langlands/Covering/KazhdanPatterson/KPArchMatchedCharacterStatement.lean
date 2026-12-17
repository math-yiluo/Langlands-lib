import Langlands.Covering.KazhdanPatterson.KPArchTestSquareStatement
import Langlands.Covering.KazhdanPatterson.KPDiscreteWordComparisonStatement
import Langlands.TraceFormula.ArchimedeanUnitaryTraceClassReduction
import Langlands.Representation.Archimedean.HarishChandraIntegratedTraceClass

/-! # Normalization on a linear space of matched archimedean tests -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Analysis Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.TraceFormula.ArchimedeanUnitary
open scoped ContDiff Manifold

/-- Absolute character agreement on a linear matching relation with a nonzero
trace forces a genuine action, one common phase, and the square trace factor. -/
def KPArchMatchedCharacterStatement : Prop :=
  ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {G : Type} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] [Finite (ConnectedComponents G)]
    (μ : Measure G) [μ.IsHaarMeasure] {A : Type} [Group A] [Fintype A]
    (j : A →* G) (ε : A →* ℂˣ), j.range ≤ Subgroup.center G →
    ∀ {U : Subgroup G} [CompactSpace U] (π : IrreducibleUnitaryHilbertRepresentation.{0,0} G U)
      {K : Type} [Field K] [NumberField K]
      [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
      (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]
      {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (σ : InfiniteAdelicGL K 2 →* (X →L[ℂ] X)) (hσ : IsIrreducibleUnitaryRepresentation σ)
      (M : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) G × SmoothCompactKernel K 2)),
    let t := fun f => operatorTrace (integratedKernel ν σ hσ.1 f)
    let q := fun b => operatorTrace (π.integratedAction 𝓘(ℝ, E) μ b)
    (∀ p ∈ M, ∀ a x, p.1.val (j a * x) = (ε a : ℂ)⁻¹ * p.1.val x) →
    (∀ p ∈ M, ‖t p.2‖ = ‖q p.1‖) → (∃ p ∈ M, t p.2 ≠ 0) →
    (∀ a v, π.action (j a) v = (ε a : ℂ) • v) ∧
    (∃ z : ℂ, ‖z‖ = 1 ∧ ∀ p ∈ M, t p.2 = z * q p.1) ∧
    KPManifoldTraceFactor 𝓘(ℝ, E) μ (fun s => q (kpArchTestSquare μ j ε s))

end Langlands.KazhdanPatterson
