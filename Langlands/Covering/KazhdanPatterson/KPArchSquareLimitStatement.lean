import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationStatement
import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityStatement
import Langlands.Covering.KazhdanPatterson.KPArchMatchedCharacterStatement

/-! # Common regular cutoffs for projected squares and their character limits -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis KPArchRadial JacquetLanglands
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean Langlands.TraceFormula.ArchimedeanUnitary
open BaseChange KTheory NumberField _root_.MeasureTheory Filter
open scoped Classical _root_.Topology Manifold ContDiff
attribute [local instance] trivialCoefficientAction

/-- A single sequence of regular transfers for each square works for every covering
character. Absolute agreement on regular pairs and a nonzero ordinary trace imply
convergence of the ordinary traces to one unit multiple of a square trace factor. -/
def KPArchSquareLimitStatement : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (C : KPTraceCoverData hζ 2 0),
  letI := C.topology
  letI := C.group
  letI := C.datum.adelicTopology
  haveI := C.datum.adelic_isTopologicalGroup C.levels
  let Γ := kpPureArchimedeanSubgroup C.datum
  let p := kpPureArchimedeanProjection C.datum
  let j := kpPureArchimedeanInl C.datum
  let U := (infiniteAdelicGLRealReductive K 2).maximalCompact.comap p
  letI : Fintype (rootsOfUnity n K) := Fintype.ofFinite _
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ] [T2Space Γ] [LocallyCompactSpace Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure],
  let T := ManifoldTestFunction 𝓘(ℝ, E) Γ
  let B := fun s : T => kpArchTestSquare μ j C.ε.val s
  let matchPair := fun (b : T) (f : SmoothCompactKernel K 2) =>
    (∀ a x, b.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x) ∧
    (∀ x ∈ tsupport b.val, ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p x) v)) ∧
    f.val.val = kpArchRegularPullback C b.val
  ∃ (d : T → ℕ → T) (u : T → ℕ → SmoothCompactKernel K 2),
    (∀ s m, matchPair (d s m) (u s m) ∧
      (∀ x, (d s m).val x = (kpArchRegularCutoff m (p x) : ℂ) * (B s).val x) ∧
      ∀ g, (u s m).val.val g = (kpArchRegularCutoff m (g ^ n) : ℂ) *
        kpArchRegularPullback C (B s).val g) ∧
    ∀ π : IrreducibleUnitaryHilbertRepresentation.{0,0} Γ U,
    let q := fun b => operatorTrace (π.integratedAction 𝓘(ℝ, E) μ b)
    (∀ s, Tendsto (fun m => q (d s m)) atTop (𝓝 (q (B s)))) ∧
    ∀ [MeasurableSpace (InfiniteAdelicGL K 2)] [BorelSpace (InfiniteAdelicGL K 2)]
      (ν : Measure (InfiniteAdelicGL K 2)) [ν.IsHaarMeasure]
      {X : Type} [NormedAddCommGroup X] [InnerProductSpace ℂ X] [CompleteSpace X]
      (σ : InfiniteAdelicGL K 2 →* (X →L[ℂ] X)) (hσ : IsIrreducibleUnitaryRepresentation σ),
    let t := fun f => operatorTrace (integratedKernel ν σ hσ.1 f)
    (∀ b f, matchPair b f → ‖t f‖ = ‖q b‖) → (∃ b f, matchPair b f ∧ t f ≠ 0) →
    (∀ a v, π.action (j a) v = (C.ε.val a : ℂ) • v) ∧
    KPManifoldTraceFactor 𝓘(ℝ, E) μ (fun s => q (B s)) ∧
    ∃ z : ℂ, ‖z‖ = 1 ∧ (∀ b f, matchPair b f → t f = z * q b) ∧
      ∀ s, Tendsto (fun m => t (u s m)) atTop (𝓝 (z * q (B s)))

end Langlands.KazhdanPatterson
