import Langlands.Endoscopy.Weighted.LocalExponential.SmallBall
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # Transport of exponential convergence along closed embeddings -/

noncomputable section

open Filter Topology NormedSpace

namespace Langlands.Endoscopy.Weighted.LocalExp

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
  [CompleteSpace K] {B : Type*} [Ring B] [Algebra K B] [TopologicalSpace B]
  [IsTopologicalAddGroup B] [ContinuousSMul K B] [T2Space B] [FiniteDimensional K B]
  {A : Type*} [NormedRing A] [NormedAlgebra K A] [CompleteSpace A] [IsUltrametricDist A]
  {p : ℕ} [Fact p.Prime] {R : ℝ}
  (hR : 0 < R) (hR1 : R ≤ 1) (hb : ∀ n : ℕ, R ^ (n - 1) ≤ ‖(n.factorial : K)‖)
  (hp : ‖(p : K)‖ < 1) (f : B →ₐ[K] A) (hf : Function.Injective f)

include hf in
omit [IsUltrametricDist K] [CharZero K] [CompleteSpace A] [IsUltrametricDist A] in
private theorem closed_of_injective : IsClosedEmbedding f :=
  LinearMap.isClosedEmbedding_of_injective (f := f.toLinearMap) (LinearMap.ker_eq_bot.mpr hf)

include hf in
omit [IsUltrametricDist K] [CharZero K] [CompleteSpace A] [IsUltrametricDist A] in
private theorem descend_limit {ι : Type*} {l : Filter ι} [l.NeBot] (u : ι → B) {a : A}
    (hu : Tendsto (fun i => f (u i)) l (𝓝 a)) : ∃ b, f b = a ∧ Tendsto u l (𝓝 b) := by
  have hc := closed_of_injective f hf
  obtain ⟨b, rfl⟩ := hc.isClosed_range.mem_of_tendsto hu (Eventually.of_forall fun i => ⟨u i, rfl⟩)
  exact ⟨b, rfl, hc.isInducing.tendsto_nhds_iff.mpr hu⟩

include hf in
omit [IsUltrametricDist K] [CharZero K] [CompleteSpace A] [IsUltrametricDist A] in
private theorem pull_series {x y : B}
    (h : HasSum (fun i : ℕ => (i.factorial : K)⁻¹ • (f x) ^ i) (f y)) :
    HasSum (fun i : ℕ => (i.factorial : K)⁻¹ • x ^ i) y := by
  apply (closed_of_injective f hf).isInducing.tendsto_nhds_iff.mpr
  simpa only [HasSum, Function.comp_def, map_sum, map_smul, map_pow] using h

include hR hR1 hb hp hf in
omit [IsUltrametricDist A] in
theorem forward_chart {x : B} (hx : ‖f x‖ < R) :
    ∃ y, HasSum (fun i : ℕ => (i.factorial : K)⁻¹ • x ^ i) y ∧
      Tendsto (fun n : ℕ => ((p : K) ^ n)⁻¹ • (y ^ (p ^ n) - 1)) atTop (𝓝 x) := by
  have h := expSeries_hasSum_exp_of_mem_ball' (f x) (mem_exp_ball hR hR1 hb hx)
  obtain ⟨y, hy, _⟩ := descend_limit f hf
    (fun s : Finset ℕ => ∑ i ∈ s, (i.factorial : K)⁻¹ • x ^ i) (l := atTop) (a := exp (f x))
    (by simpa only [HasSum, map_sum, map_smul, map_pow] using! h)
  refine ⟨y, pull_series f hf (hy.symm ▸ h), (closed_of_injective f hf).isInducing.tendsto_nhds_iff.mpr ?_⟩
  simpa only [Function.comp_def, map_smul, map_sub, map_pow, map_one, hy] using
    exp_scaled_limit hR hR1 hb hx hp

include hR hR1 hb hp hf in
theorem inverse_chart {y : B} (hy : ‖f (y-1)‖ < R) :
    ∃ x, HasSum (fun i : ℕ => (i.factorial : K)⁻¹ • x ^ i) y ∧
      Tendsto (fun n : ℕ => ((p : K) ^ n)⁻¹ • (y ^ (p ^ n) - 1)) atTop (𝓝 x) ∧
      Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) := by
  rw [map_sub, map_one] at hy
  obtain ⟨z, hz, he⟩ := exists_exp_of_norm_sub_lt hR hR1 hb _ hy
  obtain ⟨x, hx, ht⟩ := descend_limit f hf
    (fun n : ℕ => ((p : K) ^ n)⁻¹ • (y ^ (p ^ n) - 1)) (l := atTop) (a := z) (by
      simpa only [map_smul, map_sub, map_one, map_pow, he] using exp_scaled_limit hR hR1 hb hz hp)
  refine ⟨x, pull_series f hf ?_, ht, (closed_of_injective f hf).isInducing.tendsto_nhds_iff.mpr ?_⟩
  · rw [hx, ← he]
    exact expSeries_hasSum_exp_of_mem_ball' _ (mem_exp_ball hR hR1 hb hz)
  · simpa only [Function.comp_def, map_pow, hx, map_zero] using
      tendsto_pow_atTop_nhds_zero_of_norm_lt_one (hz.trans_le hR1)

end Langlands.Endoscopy.Weighted.LocalExp
