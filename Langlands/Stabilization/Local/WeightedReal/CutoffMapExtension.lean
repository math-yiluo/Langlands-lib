import Langlands.Stabilization.Local.WeightedReal.CutoffExtension

/-! # From compact tests to almost compact tests for maps given in coordinates -/

noncomputable section

open Langlands.Analysis
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- The extension argument at the end of MW V.1.2. In a closed presentation
of the target, each coordinate can use its own source cutoff. The resulting
extension is unique and satisfies the formula for every admissible cutoff. -/
def CutoffMapExtensionStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    (B Z Q : Type*) [AddCommGroup Z] [Module ℂ Z] [TopologicalSpace Z]
    [AddCommGroup Q] [Module ℂ Q] [TopologicalSpace Q] [T2Space Q]
    (e : Z →ₗ[ℂ] (B → Q))
    (T : ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] Z) : Prop :=
  letI := testTopology E X
  letI := almostCompactTopology E V H
  let localizes := fun i b =>
    ∀ f, e (T (multiplyByCutoff E V hH b f)) i = e (T f) i
  Topology.IsClosedEmbedding e → Continuous T → (∀ i, ∃ b, localizes i b) →
    (∃! L : almostCompact E V H →ₗ[ℂ] Z, Continuous L ∧ L.comp (includeCompactTest E V hH) = T) ∧
    ∀ L : almostCompact E V H →ₗ[ℂ] Z, Continuous L → L.comp (includeCompactTest E V hH) = T →
      ∀ i b, localizes i b → ∀ f, e (L f) i = e (T (cutoffFamily E V H f b)) i

end Langlands.Stabilization.Local.WeightedReal
