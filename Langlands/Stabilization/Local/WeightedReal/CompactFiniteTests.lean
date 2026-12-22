import Langlands.Stabilization.Local.WeightedReal.AlmostCompact
import Mathlib.RingTheory.Finiteness.Basic

/-! # Compact-finite approximation of manifold tests -/

noncomputable section

open Langlands.Analysis Set
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Smooth compact tests whose translates belong to one finite dimensional space.
The right action on points induces a left action on functions. -/
def compactFiniteTests (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    {M : Type*} [TopologicalSpace M] [ChartedSpace E M] {K : Type*} (r : K → M → M) :
    Submodule ℂ (ManifoldTestFunction 𝓘(ℝ, E) M) where
  carrier := {f | ∃ W : Submodule ℂ (M → ℂ), W.FG ∧ ∀ k, (fun x => f.val (r k x)) ∈ W}
  zero_mem' := ⟨⊥, Submodule.fg_bot, fun _ => zero_mem _⟩
  add_mem' := by
    rintro f g ⟨U, hU, hf⟩ ⟨V, hV, hg⟩
    exact ⟨U ⊔ V, hU.sup hV, fun k => Submodule.add_mem_sup (hf k) (hg k)⟩
  smul_mem' := by
    rintro c f ⟨U, hU, hf⟩
    exact ⟨U, hU, fun k => U.smul_mem c (hf k)⟩

/-- Density with support control, and the resulting extension of continuous
linear forms. The compact group can act through an ambient smooth family. -/
def CompactFiniteTestsStatement
    (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (M : Type*) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
    (P : Type*) [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
    (N : Type*) [TopologicalSpace N] [ChartedSpace P N] [IsManifold 𝓘(ℝ, P) ∞ N]
    (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    [T2Space K] [SecondCountableTopology K] : Prop :=
  letI := testTopology E M
  ∀ (r : K → M → M) (j : K → N) (a : M × N → M), Continuous j →
    ContMDiff (𝓘(ℝ, E).prod 𝓘(ℝ, P)) 𝓘(ℝ, E) ∞ a →
    (∀ k x, a (x, j k) = r k x) → (∀ x, r 1 x = x) → (∀ k l x, r l (r k x) = r (k * l) x) →
    (∀ f : ManifoldTestFunction 𝓘(ℝ, E) M, IsCompact (image2 r univ (tsupport f.val)) ∧
      f ∈ closure {g ∈ compactFiniteTests E r | tsupport g.val ⊆ image2 r univ (tsupport f.val)}) ∧
    Dense (compactFiniteTests E r : Set (ManifoldTestFunction 𝓘(ℝ, E) M)) ∧
    ∀ ℓ : compactFiniteTests E r →ₗ[ℂ] ℂ, Continuous ℓ →
      ∃! L : ManifoldTestFunction 𝓘(ℝ, E) M →ₗ[ℂ] ℂ, Continuous L ∧
        ∀ f : compactFiniteTests E r, L f.val = ℓ f

end Langlands.Stabilization.Local.WeightedReal
