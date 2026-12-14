import Langlands.JacquetLanglands.LocalCharacter
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Spectral separation for decaying local values of distributions -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis JacquetLanglands Filter Finset
open scoped _root_.Topology Classical

variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
  [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  {μ : Measure X} [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]

omit [BorelSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
private theorem local_smul {T : Distribution X} {x : X} {a : ℂ}
    (h : HasLocalValue μ T x a) (c : ℂ) : HasLocalValue μ (c • T) x (c * a) := by
  obtain ⟨U, hU, hx, he⟩ := h
  exact ⟨U, hU, hx, fun f hf => by simp [he f hf, mul_assoc]⟩

omit [BorelSpace X] [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] in
private theorem local_sub {T S : Distribution X} {x : X} {a b : ℂ}
    (h : HasLocalValue μ T x a) (k : HasLocalValue μ S x b) :
    HasLocalValue μ (T - S) x (a - b) := by
  obtain ⟨U, hU, hx, he⟩ := h
  obtain ⟨V, hV, hy, hd⟩ := k
  exact ⟨U ∩ V, hU.inter hV, ⟨hx, hy⟩, fun f hf => by
    rw [LinearMap.sub_apply, he f (hf.trans Set.inter_subset_left),
      hd f (hf.trans Set.inter_subset_right), sub_mul]⟩

private theorem strict_of_local_values (s : Finset ℂ) (D : ℂ → Distribution X)
    (x : X) (v : ℕ → ℂ) (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ᶠ k : ℕ in atTop, HasLocalValue μ (∑ z ∈ s, z ^ k • D z) x (v k))
    (a : ℂ) (ha : a ∈ s) (b : ℂ) (hb : b ≠ 0) (hd : HasLocalValue μ (D a) x b) :
    ‖a‖ < 1 := by
  rw [← insert_erase ha] at h
  have hn := notMem_erase a s
  generalize s.erase a = t at hn h
  induction t using Finset.induction_on generalizing D v b with
  | empty =>
    have ht := hv.mul_const b⁻¹
    rw [zero_mul] at ht
    apply tendsto_pow_atTop_nhds_zero_iff_norm_lt_one.mp
    apply ht.congr'
    filter_upwards [h] with k hk
    rw [sum_insert hn, sum_empty, add_zero] at hk
    rw [hk.unique (local_smul hd _), mul_inv_cancel_right₀ hb]
  | @insert c t hc ih =>
    simp only [mem_insert, not_or] at hn
    have hc' : c ∉ insert a t := by simp [Ne.symm hn.1, hc]
    rw [insert_comm] at h
    have ht := (hv.comp (tendsto_add_atTop_nat 1)).sub (hv.const_mul c)
    rw [mul_zero, sub_zero] at ht
    refine ih (fun z => (z - c) • D z) _ ht _
      (mul_ne_zero (sub_ne_zero.mpr hn.1) hb) (local_smul hd _) hn.2 ?_
    filter_upwards [h, (tendsto_add_atTop_nat 1).eventually h] with k hk hk'
    have hs := local_sub hk' (local_smul hk c)
    simp only [sum_insert hc', smul_add, add_sub_add_comm, smul_sum,
      ← sum_sub_distrib, smul_smul, pow_succ, mul_comm c, sub_self, zero_add] at hs
    simp only [sub_smul, smul_sub, smul_smul, mul_comm c, Function.comp_apply]
    exact hs

/-- If the sum of distributions with any single frequency is detected by
a nonzero local value, decay at the detection points forces strict spectrum. -/
theorem kpDetectedTraceDecay {ι : Type} [Fintype ι] (u : ι → ℂ) (T : ι → Distribution X)
    (i : ι) (x : X) (b : ℂ) (hb : b ≠ 0)
    (hd : HasLocalValue μ (∑ j with u j = u i, T j) x b)
    (v : ℕ → ℂ) (hv : Tendsto v atTop (𝓝 0))
    (h : ∀ᶠ k : ℕ in atTop, HasLocalValue μ (∑ j, u j ^ k • T j) x (v k)) :
    ‖u i‖ < 1 := by
  refine strict_of_local_values (univ.image u) (fun z => ∑ j with u j = z, T j)
    x v hv ?_ (u i) (mem_image_of_mem u (mem_univ i)) b hb hd
  filter_upwards [h] with k hk
  have he : ∑ z ∈ univ.image u, z ^ k • ∑ j with u j = z, T j = ∑ j, u j ^ k • T j := by
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to (fun j => mem_image_of_mem u)
      (fun j => u j ^ k • T j))
    refine sum_congr rfl fun z _ => ?_
    rw [smul_sum]
    exact sum_congr rfl fun j hj => by rw [(mem_filter.mp hj).2]
  rwa [he]

def KPDetectedTraceDecayStatement : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    [T2Space X] [LocallyCompactSpace X] [TotallyDisconnectedSpace X]
    (μ : Measure X) [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (ι : Type) [Fintype ι] (u : ι → ℂ) (T : ι → Distribution X)
    (i : ι) (x : X) (b : ℂ), b ≠ 0 →
    HasLocalValue μ (∑ j with u j = u i, T j) x b →
    ∀ v : ℕ → ℂ, Tendsto v atTop (𝓝 0) →
      (∀ᶠ k : ℕ in atTop, HasLocalValue μ (∑ j, u j ^ k • T j) x (v k)) → ‖u i‖ < 1

theorem kpDetectedTraceDecay_proof : KPDetectedTraceDecayStatement := by
  intro X _ _ _ _ _ _ μ _ _ ι _
  exact kpDetectedTraceDecay (μ := μ)

end Langlands.KazhdanPatterson
