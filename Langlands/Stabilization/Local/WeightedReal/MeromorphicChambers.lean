import Langlands.Stabilization.Local.WeightedReal.InducedWeightedTrace
import Langlands.Stabilization.Local.WeightedReal.WeakRay

/-! # Smooth chamber values from meromorphic continuation with hyperplane singularities -/

noncomputable section

open Filter Set Langlands.GMFamily Langlands.Analysis.Meromorphic
open Langlands.Analysis.SeveralComplex
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

universe u v w z r s

/-- A locally finite collection of zero loci of entire scalar functions.
In particular these can be the affine root hyperplanes of a continuation. -/
def LocallyFiniteDivisors {Z : Type r} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
    (D : Set (Set Z)) : Prop :=
  LocallyFinite (fun d : D => (d : Set Z)) ∧
    ∀ d ∈ D, ∃ f : Z → ℂ, Differentiable ℂ f ∧ d = {ν | f ν = 0}

/-- A weak meromorphic vector in each chamber gives the trace construction's
regular ray after postcomposition and analytic scalar multiplication. -/
def MeromorphicChambersStatement : Prop :=
  ∀ {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E), IsRootSet R → IsLeviSpace R a →
    ∀ {V : Type v} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
      {I : Type w} {H : I → Type z} [∀ i, NormedAddCommGroup (H i)] [∀ i, NormedSpace ℂ (H i)]
      (ℓ : ∀ i, V →L[ℂ] H i) (B : ∀ i, Finset E → StrongDual ℝ a → H i →L[ℂ] H i) (x : V)
      {Z : Type r} [NormedAddCommGroup Z] [NormedSpace ℂ Z]
      (n : ℕ) (e : StrongDual ℝ a ≃L[ℝ] (Fin n → ℝ)) (C : (Fin n → ℂ) ≃L[ℂ] Z) (ν : Z)
      {Y : Finset E → Type s} [∀ S, AddCommGroup (Y S)] [∀ S, Module ℂ (Y S)]
      [∀ S, TopologicalSpace (Y S)] (F : ∀ S, Z → Y S) (L : ∀ S, Y S →L[ℂ] V)
      (p : Finset E → StrongDual ℝ a → ℂ) (D : Finset E → Set (Set Z)),
      (∀ S ∈ parabolics R a, LocallyFiniteDivisors (D S) ∧
        IsMeromorphicOn 𝓘(ℂ, Z) (F S) (⋃₀ D S)ᶜ ∧ AnalyticAt ℝ (p S) 0) →
      (∀ i, ∀ S ∈ parabolics R a, ∀ᶠ Λ in 𝓝 (0 : StrongDual ℝ a),
        let η := ν + C (realSlice 0 (e Λ))
        η ∉ ⋃₀ D S → ℓ i (p S Λ • L S (F S η)) = B i S Λ (ℓ i x)) →
      HasRayValues R a ℓ B x

end Langlands.Stabilization.Local.WeightedReal
