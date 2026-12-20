import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationStatement
import Langlands.Covering.KazhdanPatterson.KPArchCharacterDensityStatement

/-! # Exact archimedean trace interpolation by regular matched pairs -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 240000
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis KPArchRadial JacquetLanglands
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean
open BaseChange KTheory NumberField _root_.MeasureTheory
open scoped Classical Manifold ContDiff
attribute [local instance] trivialCoefficientAction

/-- Preserve finitely many local integrals and character traces exactly using an affine
combination of regular cutoffs taken arbitrarily far out in the sequence. -/
def KPArchRegularInterpolationStatement : Prop :=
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
  ∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [ChartedSpace E Γ] [LieGroup 𝓘(ℝ, E) ∞ Γ] [T2Space Γ] [SecondCountableTopology Γ]
    [MeasurableSpace Γ] [BorelSpace Γ] (μ : Measure Γ) [μ.IsHaarMeasure]
    (b : ManifoldTestFunction 𝓘(ℝ, E) Γ),
    (∀ a x, b.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * b.val x) →
  ∀ (I J : Type) [Finite I] [Finite J] (Θ : I → Γ → ℂ), (∀ i, LocallyIntegrable (Θ i) μ) →
  ∀ (π : J → IrreducibleUnitaryHilbertRepresentation.{0,0} Γ U) (N : ℕ),
  ∃ (S : Finset ℕ) (c : ℕ → ℂ) (d : ManifoldTestFunction 𝓘(ℝ, E) Γ) (u : SmoothCompactKernel K 2),
    (∑ m ∈ S, c m) = 1 ∧
    (∀ x, d.val x = (∑ m ∈ S, c m * (kpArchRegularCutoff (N + m) (p x) : ℂ)) * b.val x) ∧
    (∀ a x, d.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * d.val x) ∧
    tsupport d.val ⊆ tsupport b.val ∧
    (∀ x ∈ tsupport d.val, ∀ v, IsRegularSemisimple (infiniteCoordinates K 2 (p x) v)) ∧
    u.val.val = kpArchRegularPullback C d.val ∧
    (∀ i, (∫ x, d.val x * Θ i x ∂μ) = ∫ x, b.val x * Θ i x ∂μ) ∧
    ∀ l, operatorTrace ((π l).integratedAction 𝓘(ℝ, E) μ d) =
      operatorTrace ((π l).integratedAction 𝓘(ℝ, E) μ b)

end Langlands.KazhdanPatterson
