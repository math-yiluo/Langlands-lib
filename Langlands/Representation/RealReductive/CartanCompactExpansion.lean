import Langlands.Representation.RealReductive.CartanChamberExpansion
noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup
open scoped Classical ContDiff Manifold TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup


attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
open Filter _root_.Topology
local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "W" => rootReflectionGroup H
local notation "S" => (𝔱.toSubmodule ⊓ R.pSpace)
local notation "ι" => R.splitCartanInclusion 𝔱
variable {X₀ : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X₀)
  (C : WeightBasis (R.cartanSliceSubalgebra 𝔱))

/-- The regular numerator expansions and the translated sign conclusion
on the entire closed chamber of each regular base point. -/
structure HasCartanRateSigns [Fintype W] (θ : G → ℂ) (ν μ : H →ₗ[ℂ] ℂ) : Prop where
  local_expansion : R.HasRegularCartanNumerators B C θ (fun w : W => w.val ν)
  signed : ∀ (k : R.cartanSubgroup 𝔱) (d : ↥S), (k : G) ∈ R.maximalCompact →
    R.IsRegular ((k : G) * R.exp d.val) → ∃ c : W → ℂ,
      R.HasCartanSliceNumerator B (C.rho X₀) ((k : G) * R.exp d.val) θ (fun w : W => w.val ν) c ∧
      ∀ w, c w ≠ 0 → ∀ Y : ↥S, (∀ β ∈ R.fixedPositiveRoots k d, 0 ≤ R.cartanSplitRoot 𝔱 β Y) →
        R.sliceSplitRate (w.val μ) Y ≤ 0

variable {R B C} {θ : G → ℂ} {ν μ : R.cartanSliceSubalgebra 𝔱 →ₗ[ℂ] ℂ}
  {k b : R.cartanSubgroup 𝔱} {d : ↥(𝔱.toSubmodule ⊓ R.pSpace)}
  {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  {j : Z →ₗ[ℝ] 𝔱} {N : 𝔱}

private theorem compact_normal_shift (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hk : (k : G) ∈ R.maximalCompact) (hb : (b : G) = (k : G) * R.exp d.val)
    (hN : (N : R.lieAlgebra) ∈ R.realKAlgebra) (s : ℝ) :
    ∃ m : R.cartanSubgroup 𝔱, (m : G) = (k : G) * R.cartanSlice 𝔱 (s • N) ∧
      (m : G) ∈ R.maximalCompact ∧ (b : G) * R.cartanSlice 𝔱 (s • N) = (m : G) * R.exp d.val := by
  have hm : ((s • N : 𝔱) : R.lieAlgebra) ∈ R.lieZeroGroup :=
    (R.mem_lieZeroGroup_iff_exp _).mpr (by rw [h₀]; trivial)
  let y := cartanExponential ht (Multiplicative.ofAdd ⟨s • N, (s • N : 𝔱).property, hm⟩)
  refine ⟨k * y, rfl, R.maximalCompact.mul_mem hk
    (R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem s hN)), ?_⟩
  change (b : G) * R.cartanSlice 𝔱 (s • N) = (k : G) * R.cartanSlice 𝔱 (s • N) * R.exp d.val
  rw [hb, show R.exp d.val = R.cartanSlice 𝔱 (ι d) from rfl, mul_assoc, mul_assoc,
    ← R.cartanSlice_add 𝔱 ht.1, ← R.cartanSlice_add 𝔱 ht.1, add_comm]

set_option maxHeartbeats 1600000 in
theorem HasCartanRateSigns.compact_expansion [Fintype W] (hc : R.HasCartanRateSigns B C θ ν μ)
    (h₀ : R.zeroGroup = ⊤) (ht : R.IsThetaStableCartan 𝔱)
    (hk : (k : G) ∈ R.maximalCompact) (hb : (b : G) = (k : G) * R.exp d.val)
    (hw : R.IsCartanWallChart b j N) (hN : (N : R.lieAlgebra) ∈ R.realKAlgebra) :
    ∃ c : W → ℂ,
      (∀ᶠ p in 𝓝 (0 : Z × ℝ), 0 < p.2 →
        R.cartanSliceDenominator B C b (j p.1 + p.2 • N) *
          θ ((b : G) * R.cartanSlice 𝔱 (j p.1 + p.2 • N)) =
        schmidCartanWallExpansion (fun w : W => R.cartanSliceRestrictForm 𝔱 (w.val ν)) c
          (j p.1 + p.2 • N)) ∧
      ∀ w, c w ≠ 0 → ∀ Y : ↥S, (∀ β ∈ R.fixedPositiveRoots k d, 0 ≤ R.cartanSplitRoot 𝔱 β Y) →
        R.sliceSplitRate (w.val μ) Y ≤ 0 := by
  obtain ⟨s, hs, he⟩ := (hw.continue_positive h₀ ht (hc.local_expansion.slice ht.1 b)).exists
  obtain ⟨m, hm, hmK, hme⟩ := compact_normal_shift h₀ ht hk hb hN s
  obtain ⟨a, ha, hsign⟩ := hc.signed m d hmK (hme ▸ hs)
  rw [← hme] at ha
  refine ⟨R.cartanRebase (fun w : W => w.val ν) (C.rho X₀) (s • N) a, ?_, ?_⟩
  · exact he _ (HasCartanSliceNumerator.based (b := b) (C := C) (x := s • N) ht.1 ha)
  intro w hw Y hy
  refine hsign w ?_ Y ?_
  · intro hn
    exact hw (by simp only [cartanRebase, hn, mul_zero, zero_div])
  intro β hβ
  have hf := (isFixedRealRoot_mul_slice_iff ht hm hβ.1.1
    (cartanRoot_re_eq_zero_of_mem_realKAlgebra ht hβ.1.1.1 (s • N)
      (R.realKAlgebra.smul_mem s hN))).mp hβ.1
  exact hy β ⟨hf, hβ.2⟩

end Langlands.RealReductive.RealReductiveGroup
