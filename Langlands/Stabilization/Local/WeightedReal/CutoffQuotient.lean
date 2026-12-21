import Langlands.Stabilization.Local.WeightedReal.CutoffExtension
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Height cutoffs on quotients of real test spaces -/

noncomputable section

open Langlands.Analysis
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  {X : Type*} [TopologicalSpace X] [ChartedSpace E X]
  (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace V A]
  (H : X → A) (K : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) X))

/-- Take the class modulo `K` of every compactly supported cutoff. -/
def cutoffClasses : almostCompact E V H →ₗ[ℂ]
    (ManifoldTestFunction 𝓘(ℝ, V) A → (ManifoldTestFunction 𝓘(ℝ, E) X ⧸ K)) :=
  LinearMap.pi fun b => K.mkQ.comp ((LinearMap.proj b).comp (cutoffFamily E V H))

/-- The subspace of almost compact tests whose every height cutoff belongs to `K`. -/
def almostCompactKernel : Submodule ℂ (almostCompact E V H) :=
  LinearMap.ker (cutoffClasses E V H K)

/-- The cutoff map on the almost compact quotient. -/
def quotientCutoffs : (almostCompact E V H ⧸ almostCompactKernel E V H K) →ₗ[ℂ]
    (ManifoldTestFunction 𝓘(ℝ, V) A → (ManifoldTestFunction 𝓘(ℝ, E) X ⧸ K)) :=
  (almostCompactKernel E V H K).liftQ (cutoffClasses E V H K) le_rfl

/-- Product presentation for a closed submodule preserved by height multiplication.
This is the test space part of the passage from `P` to `IP` in MW V.1.2. -/
def CutoffQuotientStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (H : X → A) (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    (K : Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) X))
    (hK : ∀ b, K ≤ K.comap (multiplyByCutoff E V hH b)) : Prop :=
  letI := testTopology E X
  letI := almostCompactTopology E V H
  let M := fun b => K.mapQ K (multiplyByCutoff E V hH b) (hK b)
  IsClosed (K : Set (ManifoldTestFunction 𝓘(ℝ, E) X)) →
    IsClosed (almostCompactKernel E V H K : Set (almostCompact E V H)) ∧
    Topology.IsClosedEmbedding (quotientCutoffs E V H K) ∧
    Set.range (quotientCutoffs E V H K) = {φ | ∀ b c, M c (φ b) = M b (φ c)}

end Langlands.Stabilization.Local.WeightedReal
