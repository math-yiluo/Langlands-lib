import Langlands.Stabilization.Local.WeightedReal.CutoffExtension
import Langlands.Stabilization.Local.WeightedReal.OrbitalSpan

/-! # Height cutoffs on a span of orbital integrals -/

noncomputable section

open Langlands.Analysis Filter Set
open scoped Manifold ContDiff Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Distributional support on the original test manifold, defined by local detection. -/
def orbitalTestSupport {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {Y : Type*} [TopologicalSpace Y] [ChartedSpace F Y]
    (δ : ManifoldTestFunction 𝓘(ℝ, F) Y →ₗ[ℂ] ℂ) : Set Y :=
  {y | ∀ U ∈ 𝓝 y, ∃ f : ManifoldTestFunction 𝓘(ℝ, F) Y, Function.support f.val ⊆ U ∧ δ f ≠ 0}

/-- The cutoff formula for a pairing on an orbital span, at fixed measure
coordinates. The relevant heights are projected from the support of the
actual linear form on the Levi tests. -/
def OrbitalCutoffStatement
    (F : Type*) [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (Y : Type*) [TopologicalSpace Y] [T2Space Y] [SecondCountableTopology Y]
    [ChartedSpace F Y] [IsManifold 𝓘(ℝ, F) ∞ Y]
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : Type*) [TopologicalSpace X] [T2Space X] [ChartedSpace E X]
    [IsManifold 𝓘(ℝ, E) ∞ X]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    (A : Type*) [TopologicalSpace A] [T2Space A] [SecondCountableTopology A]
    [ChartedSpace V A] [IsManifold 𝓘(ℝ, V) ∞ A]
    (K : Y → A) (H : X → A) (hK : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, V) ∞ K)
    (hH : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, V) ∞ H)
    {T : Type*} (h : T → A) (O : T → ManifoldTestFunction 𝓘(ℝ, F) Y →ₗ[ℂ] ℂ)
    (J : orbitalSpan O →ₗ[ℂ] ManifoldTestFunction 𝓘(ℝ, E) X →ₗ[ℂ] ℂ) : Prop :=
  letI := testTopology E X
  letI := almostCompactTopology E V H
  (∀ (t : T) b f, O t (multiplyByCutoff F V hK b f) = b.val (h t) * O t f) →
  (∀ t : T, let j := J ⟨O t, mem_orbitalSpan O t⟩
    Continuous j ∧ ∀ b f, j (multiplyByCutoff E V hH b f) = b.val (h t) * j f) →
  (∀ δ : orbitalSpan O, (K '' orbitalTestSupport δ.val).Finite) ∧
  ∃! L : orbitalSpan O →ₗ[ℂ] almostCompact E V H →ₗ[ℂ] ℂ, ∀ δ,
    Continuous (L δ) ∧ (L δ).comp (includeCompactTest E V hH) = J δ ∧
    ∀ b : ManifoldTestFunction 𝓘(ℝ, V) A,
      (∀ z ∈ K '' orbitalTestSupport δ.val, ∀ᶠ a in 𝓝 z, b.val a = 1) →
      ∀ f, L δ f = J δ (cutoffFamily E V H f b)

#check OrbitalCutoffStatement

end Langlands.Stabilization.Local.WeightedReal
