import Langlands.Stabilization.Local.Weighted.Expansions.RankOneOrders
import Langlands.HarmonicAnalysis.SmoothWeakIntegral

/-! # Projection of the unnormalized rank-one integrals -/

namespace Langlands.Stabilization.Local.Weighted.Expansions

open MeasureTheory Filter HarmonicAnalysis.SmoothWeakIntegral RankOne
open scoped Topology

universe u v w

/-- On the common opposite radical, restriction of source sections
commutes with weak integration. The target chart then detects the
comparison of the meromorphic families. -/
def RankOneIntegralStatement : Prop :=
  ∀ {G H M N : Type u} [Group G] [Group H] [Group M] [Group N]
    [TopologicalSpace M] [TopologicalSpace N] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    (i : G →* H) (m : M →* N) (U : Subgroup G) [MeasurableSpace U] (du : Measure U)
    (K : Set G) {Z : Type v} [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ N Z),
    smoothVectors (Representation.dual (τ.comp m)) ≤ smoothVectors τ.dual →
    ∀ {I : Type w} [Fintype I] {D : I → Type v}
      [∀ j, AddCommGroup (D j)] [∀ j, Module ℂ (D j)]
      (σ : ∀ j, Representation ℂ M (D j)), (∀ j, IsSmooth (σ j)) →
    ∀ (ε : ∀ j, Representation.IntertwiningMap (τ.comp m) (σ j))
      {V W : Type v} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      {X Y : I → Type v} [∀ j, AddCommGroup (X j)] [∀ j, Module ℂ (X j)]
      [∀ j, AddCommGroup (Y j)] [∀ j, Module ℂ (Y j)]
      (A : ℂ → V →ₗ[ℂ] W) (B : ∀ j, ℂ → X j →ₗ[ℂ] Y j),
    WeakMeromorphic A → (∀ j, WeakMeromorphic (B j)) →
    ∀ (p : ∀ j, V →ₗ[ℂ] X j) (q : ∀ j, W →ₗ[ℂ] Y j) (e : ∀ j, Y j →ₗ[ℂ] W),
      (∀ j, Function.Surjective (p j)) → (∀ y, ∑ j, e j (q j y) = y) →
    ∀ (F : ℂ → V → H → Z) (f : ∀ j, ℂ → X j → G → D j)
      (T : ℂ → W → H → Z) (t : ∀ j, ℂ → Y j → G → D j),
      (∀ j z y y', (∀ k ∈ K, t j z y k = t j z y' k) → y = y') →
      (∀ j z x g, ε j (F z x (i g)) = f j z (p j x) g) →
      (∀ j z y k, k ∈ K → ε j (T z y (i k)) = t j z (q j y) k) →
      (∀ j x, ∃ a : ℂ, ∀ᶠ z in 𝓝 a, ∀ k ∈ K,
        HasIntegral τ du (fun u => F z x (i u.val * i k)) (T z (A z x) (i k)) ∧
        HasIntegral (σ j) du (fun u => f j z (p j x) (u.val * k)) (t j z (B j z (p j x)) k)) →
      (∀ j x, ∃ a : ℂ, ∀ᶠ z in 𝓝 a, q j (A z x) = B j z (p j x)) ∧
      (∀ n, OrderBound A n ↔ ∀ j, OrderBound (B j) n) ∧
      (HasPole A ↔ ∃ j, HasPole (B j))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RankOneIntegralStatement
