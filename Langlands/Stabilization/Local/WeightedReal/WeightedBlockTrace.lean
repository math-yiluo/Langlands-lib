import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.Normed.Module.Seminorm.Basic

/-! # Summing weighted traces over compact types -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

/-- Trace on a compact type, with the weight acting after the compression
of the integrated test operator. -/
def weightedBlock {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    [FiniteDimensional ℂ V] (W U : V →L[ℂ] V) : ℂ :=
  LinearMap.trace ℂ V (W.comp U).toLinearMap

/-- The compact type summation step. The index `i` denotes the inducing
representation and `v` is the real coordinate on the imaginary axis. -/
def WeightedBlockTraceStatement
    (T : Type*) [AddCommGroup T] [Module ℂ T] [TopologicalSpace T] [IsTopologicalAddGroup T]
    (A : Type*) [SeminormedAddCommGroup A] (ι κ : Type*) (V : ι → κ → Type*)
    [∀ i k, NormedAddCommGroup (V i k)] [∀ i k, InnerProductSpace ℂ (V i k)]
    [∀ i k, FiniteDimensional ℂ (V i k)] : Prop :=
  ∀ (r : ι → ℝ) (w : κ → ℝ) (p D : ℕ) (C : ℝ)
    (W : ∀ i k, A → (V i k →L[ℂ] V i k))
    (U : ∀ i k, A → T →ₗ[ℂ] (V i k →L[ℂ] V i k)),
    (∀ i, 1 ≤ r i) → (∀ k, 1 ≤ w k) → Summable (fun k => (w k ^ p)⁻¹) → 0 ≤ C →
    (∀ i k, Continuous (W i k)) → (∀ i k f, Continuous (fun v => U i k v f)) →
    (∀ i k v, (Module.finrank ℂ (V i k) : ℝ) ≤ C * (r i * (1 + ‖v‖) * w k) ^ D ∧
      ‖W i k v‖ ≤ C * (r i * (1 + ‖v‖) * w k) ^ D) →
    (∀ n : ℕ, ∃ α : Seminorm ℂ T, Continuous α ∧
      ∀ i k v f, ‖U i k v f‖ * (r i * (1 + ‖v‖) * w k) ^ n ≤ α f) →
    let z := fun i k v f => weightedBlock (W i k v) (U i k v f)
    ∃ J : ι → A → T →L[ℂ] ℂ,
      (∀ i v f, HasSum (fun k => z i k v f) (J i v f)) ∧
      (∀ i f, Continuous (fun v => J i v f)) ∧
      (∀ i v f (s : Finset κ), (∀ k ∉ s, U i k v f = 0) →
        J i v f = ∑ k ∈ s, z i k v f) ∧
      ∀ N : ℕ, ∃ β : Seminorm ℂ T, Continuous β ∧ ∀ i v f,
        Summable (fun k => ‖z i k v f‖) ∧
        (∑' k, ‖z i k v f‖) * r i ^ N * (1 + ‖v‖) ^ N ≤ β f ∧
        ‖J i v f‖ * r i ^ N * (1 + ‖v‖) ^ N ≤ β f

end Langlands.Stabilization.Local.WeightedReal
