import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Tactic.Group

/-! # Overlap of compact sets under conjugation -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Set Topology
open scoped Pointwise

namespace Langlands.Analysis

private lemma integral_preimage_one {X Y : Type*} [MeasurableSpace X] (μ : Measure X)
    (f : X → Y) (s : Set Y) (hs : MeasurableSet (f ⁻¹' s)) :
    ∫ x, s.indicator (1 : Y → ℝ) (f x) ∂μ = μ.real (f ⁻¹' s) := by
  rw [← integral_indicator_one hs]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by by_cases h : f x ∈ s <;> simp [indicator, h]

variable {H N : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [T2Space H]
  [SecondCountableTopology H] [MeasurableSpace H] [BorelSpace H]
  [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N] [LocallyCompactSpace N]

/-- Parameters giving two points of `C` after changing variables in a double integral. -/
def haarConjugationOverlap (C : Set H) (a z : H) : Set H :=
  {v | v ∈ C ∧ z * v * a⁻¹ ∈ C}

omit [SecondCountableTopology H] [SecondCountableTopology N] [LocallyCompactSpace N] in
private lemma integral_shift_slice_le (ν : Measure N) [ν.IsHaarMeasure]
    (j : N →* H) (hj : IsClosedEmbedding j) {C : Set H} (hC : IsCompact C)
    (D : Set N) (a z u : H) (σ : N ≃ₜ* N) (r : ℝ) (hr : 0 ≤ r)
    (hσ : ∀ n, j (σ n) = a * j n * a⁻¹)
    (hν : ∀ f : N → ℝ, ∫ n, f (σ n) ∂ν = r * ∫ n, f n ∂ν) :
    ∫ n in D, (haarConjugationOverlap C a z).indicator (1 : H → ℝ) (u * j n) ∂ν ≤
      r * ν.real (j ⁻¹' (C⁻¹ * C)) := by
  let S := haarConjugationOverlap C a z
  have hS : IsClosed S := hC.isClosed.inter (hC.isClosed.preimage
    (show Continuous (fun v => z * v * a⁻¹) by fun_prop))
  let U := (fun n => u * j n) ⁻¹' S
  have hU : MeasurableSet U := hS.measurableSet.preimage
    (continuous_const.mul hj.continuous).measurable
  rw [integral_preimage_one _ _ _ hU, measureReal_restrict_apply hU]
  by_cases hu : U.Nonempty
  · obtain ⟨n₀, hn₀⟩ := hu
    let T := j ⁻¹' (C⁻¹ * C)
    have hT := hj.isCompact_preimage (hC.inv.mul hC)
    let L := (fun n => (σ n₀)⁻¹ * n) ⁻¹' T
    have hL : IsCompact L := (Homeomorph.mulLeft (σ n₀)⁻¹).isCompact_preimage.mpr hT
    have hW : IsCompact (σ ⁻¹' L) := σ.toHomeomorph.isCompact_preimage.mpr hL
    have hsub : U ∩ D ⊆ σ ⁻¹' L := by
      rintro n ⟨hn, -⟩
      change j ((σ n₀)⁻¹ * σ n) ∈ C⁻¹ * C
      refine ⟨(z * (u * j n₀) * a⁻¹)⁻¹, inv_mem_inv.mpr hn₀.2,
        z * (u * j n) * a⁻¹, hn.2, ?_⟩
      rw [map_mul, map_inv, hσ, hσ]
      group
    have he := hν (L.indicator 1)
    rw [integral_preimage_one _ _ _ hW.measurableSet, integral_indicator_one hL.measurableSet] at he
    have hlt : ν.real L = ν.real T := by
      simp only [Measure.real, L, measure_preimage_mul]
    exact (measureReal_mono hsub hW.measure_lt_top.ne).trans_eq (he.trans (congrArg (r * ·) hlt))
  · rw [show U = ∅ from not_nonempty_iff_eq_empty.mp hu]
    simp only [empty_inter, measureReal_empty]
    exact mul_nonneg hr measureReal_nonneg

/-- The measure of a compact overlap is at most a constant times the inverse
modulus of conjugation on a closed subgroup normalized by `a`. -/
theorem exists_haar_conjugation_overlap_bound (μ : Measure H) [μ.IsHaarMeasure]
    [μ.IsMulRightInvariant] (ν : Measure N) [ν.IsHaarMeasure]
    (j : N →* H) (hj : IsClosedEmbedding j) {C : Set H} (hC : IsCompact C) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (a z : H) (σ : N ≃ₜ* N) (r : ℝ), 0 ≤ r →
      (∀ n, j (σ n) = a * j n * a⁻¹) →
      (∀ f : N → ℝ, ∫ n, f (σ n) ∂ν = r * ∫ n, f n ∂ν) →
      μ.real (haarConjugationOverlap C a z) ≤ B * r := by
  obtain ⟨D, hD, hD1⟩ := exists_compact_mem_nhds (1 : N)
  have hd : 0 < ν.real D := ENNReal.toReal_pos (ν.measure_pos_of_mem_nhds hD1).ne'
    hD.measure_lt_top.ne
  let E := C * (j '' D)⁻¹
  have hE : IsCompact E := hC.mul (hD.image hj.continuous).inv
  let T := j ⁻¹' (C⁻¹ * C)
  refine ⟨μ.real E * ν.real T / ν.real D, div_nonneg
    (mul_nonneg measureReal_nonneg measureReal_nonneg) hd.le, ?_⟩
  intro a z σ r hr hσ hν
  let S := haarConjugationOverlap C a z
  have hS : IsClosed S := hC.isClosed.inter (hC.isClosed.preimage
    (show Continuous (fun v => z * v * a⁻¹) by fun_prop))
  have : IsFiniteMeasure (ν.restrict D) := ⟨by simpa using hD.measure_lt_top (μ := ν)⟩
  have : IsFiniteMeasure (μ.restrict E) := ⟨by simpa using hE.measure_lt_top (μ := μ)⟩
  let F := fun (n : N) (u : H) => S.indicator (1 : H → ℝ) (u * j n)
  have hF : Integrable (Function.uncurry F) ((ν.restrict D).prod (μ.restrict E)) := by
    have hm : Continuous (fun p : N × H => p.2 * j p.1) :=
      continuous_snd.mul (hj.continuous.comp continuous_fst)
    exact (integrable_const (1 : ℝ)).indicator (hS.measurableSet.preimage hm.measurable)
  have hconst : ∀ n ∈ D, ∫ u in E, F n u ∂μ = μ.real S := by
    intro n hn
    have hs : (fun u => u * j n) ⁻¹' S ⊆ E := by
      intro u hu
      exact ⟨u * j n, hu.1, (j n)⁻¹, inv_mem_inv.mpr (mem_image_of_mem j hn),
        mul_inv_cancel_right _ _⟩
    have hm : MeasurableSet ((fun u => u * j n) ⁻¹' S) := hS.measurableSet.preimage (measurable_id.mul_const (j n))
    unfold F
    rw [integral_preimage_one _ (fun u => u * j n) _ hm, measureReal_restrict_apply hm,
      inter_eq_self_of_subset_left hs]
    simp only [Measure.real, measure_preimage_mul_right]
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  calc
    μ.real S * ν.real D = ∫ n in D, ∫ u in E, F n u ∂μ ∂ν := by
      rw [setIntegral_congr_fun hD.measurableSet (g := fun _ => μ.real S) hconst,
        setIntegral_const, smul_eq_mul, mul_comm]
    _ = ∫ u in E, ∫ n in D, F n u ∂ν ∂μ := integral_integral_swap hF
    _ ≤ ∫ _u in E, r * ν.real T ∂μ := integral_mono hF.integral_prod_right (integrable_const _)
      (fun u => integral_shift_slice_le ν j hj hC D a z u σ r hr hσ hν)
    _ = μ.real E * ν.real T * r := by rw [setIntegral_const, smul_eq_mul, mul_comm r,
      mul_assoc]

end Langlands.Analysis
