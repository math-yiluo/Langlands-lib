import Langlands.Analysis.ManifoldChartDistribution

/-! # Almost compact support over a real height space -/

noncomputable section

open Langlands.Analysis TopologicalSpace
open scoped Manifold ContDiff Topology Distributions

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
  (X : Type*) [TopologicalSpace X] [ChartedSpace E X]

/-- The usual locally convex topology on smooth compactly supported complex tests.
It is final among locally convex vector topologies for extension by zero from charts. -/
@[instance_reducible] def testTopology [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    TopologicalSpace (ManifoldTestFunction 𝓘(ℝ, E) X) :=
  sInf {t : TopologicalSpace (ManifoldTestFunction 𝓘(ℝ, E) X) |
    (∀ x : X, @Continuous _ _ _ t (ManifoldTestFunction.ofOpenChartTest 𝓘(ℝ, E) x)) ∧
    @IsTopologicalAddGroup _ t _ ∧ @ContinuousSMul ℝ _ _ _ t ∧
    @LocallyConvexSpace ℝ _ _ _ _ _ t}

variable {X} (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V]
  {A : Type*} [TopologicalSpace A] [ChartedSpace V A] (H : X → A)

/-- The space `C^∞_ac` relative to `H`. Each height cutoff must give a smooth
compactly supported test on the original manifold. -/
def almostCompact : Submodule ℂ (X → ℂ) where
  carrier := {f | ∀ b : ManifoldTestFunction 𝓘(ℝ, V) A,
    (fun x => b.val (H x) * f x) ∈ manifoldTestFunctions 𝓘(ℝ, E) X}
  zero_mem' := by
    intro b
    simp only [Pi.zero_apply, mul_zero]
    exact (manifoldTestFunctions 𝓘(ℝ, E) X).zero_mem
  add_mem' := by
    intro f g hf hg b
    simp only [Pi.add_apply, mul_add]
    exact (manifoldTestFunctions 𝓘(ℝ, E) X).add_mem (hf b) (hg b)
  smul_mem' := by
    intro c f hf b
    simp only [Pi.smul_apply, mul_smul_comm]
    exact (manifoldTestFunctions 𝓘(ℝ, E) X).smul_mem c (hf b)

/-- The product map of MW V.1.2, evaluated at every compactly supported height test. -/
def cutoffFamily : almostCompact E V H →ₗ[ℂ]
    (ManifoldTestFunction 𝓘(ℝ, V) A → ManifoldTestFunction 𝓘(ℝ, E) X) where
  toFun f b := ⟨fun x => b.val (H x) * f.val x, f.property b⟩
  map_add' f g := by
    funext b
    apply Subtype.ext
    funext x
    exact mul_add _ _ _
  map_smul' c f := by
    funext b
    apply Subtype.ext
    funext x
    change b.val (H x) * (c • f.val x) = c • (b.val (H x) * f.val x)
    rw [mul_smul_comm]

/-- The compatibility equations defining the subspace `P` of the product. -/
def CompatibleCutoffs (φ : ManifoldTestFunction 𝓘(ℝ, V) A → ManifoldTestFunction 𝓘(ℝ, E) X) :
    Prop := ∀ b c x, c.val (H x) * (φ b).val x = b.val (H x) * (φ c).val x

/-- Topology induced by all height cutoffs with the usual test space topology in each factor. -/
@[instance_reducible] def almostCompactTopology [T2Space X] [IsManifold 𝓘(ℝ, E) ∞ X] :
    TopologicalSpace (almostCompact E V H) :=
  letI := testTopology E X
  .induced (cutoffFamily E V H) inferInstance

/-- MW V.1.2, pp. 468–469. The cutoff map identifies the almost compactly
supported tests with the closed subspace of compatible families. A neighborhood
of zero only needs to control finitely many cutoffs. -/
def AlmostCompactPresentationStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [SecondCountableTopology X]
    [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A] (H : X → A) : Prop :=
  letI := testTopology E X
  letI := almostCompactTopology E V H
  Topology.IsClosedEmbedding (cutoffFamily E V H) ∧
  Set.range (cutoffFamily E V H) = {φ | CompatibleCutoffs E V H φ} ∧
  ∀ U : Set (almostCompact E V H), U ∈ 𝓝 0 ↔
    ∃ (s : Finset (ManifoldTestFunction 𝓘(ℝ, V) A))
      (W : ManifoldTestFunction 𝓘(ℝ, V) A → Set (ManifoldTestFunction 𝓘(ℝ, E) X)),
      (∀ b, W b ∈ 𝓝 0) ∧ {f | ∀ b ∈ s, cutoffFamily E V H f b ∈ W b} ⊆ U

end Langlands.Stabilization.Local.WeightedReal
