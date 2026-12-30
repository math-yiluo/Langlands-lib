import Langlands.Stabilization.Local.WeightedReal.ReducedWeightIntegral
import Langlands.Stabilization.Local.WeightedReal.LogarithmicWeightProof
import Langlands.Stabilization.Local.WeightedReal.PolynomialLogIntegralProof

/-! # Integrating the spectral polynomial on a bounded region -/

noncomputable section

open Classical Filter MeasureTheory Langlands.GMFamily Langlands.Endoscopy.Weighted
open scoped Topology

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

private lemma ae_nonzero_poly {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (μ : Measure V) [μ.IsAddHaarMeasure] {d : ℕ} {p : V → F}
    (hp : PolynomialOnLines d p) (hw : ∃ x, p x ≠ 0) {K U : Set V}
    (hK : IsCompact K) (hU : MeasurableSet U) (hUK : U ⊆ K) :
    ∀ᵐ x ∂μ.restrict U, p x ≠ 0 := by
  obtain ⟨w, hw⟩ := hw
  obtain ⟨C, hC, h⟩ := realPolynomialSublevel V F μ K {w} hK isCompact_singleton d
  rw [ae_iff, Measure.restrict_apply' hU]
  let Z := {x | ¬p x ≠ 0} ∩ U
  have hz : Z ⊆ K := fun _ hx => hUK hx.2
  change μ Z = 0
  rw [← measureReal_eq_zero_iff ((measure_mono hz).trans_lt hK.measure_lt_top).ne]
  by_contra hne
  have hpos : 0 < μ.real Z := lt_of_le_of_ne measureReal_nonneg (Ne.symm hne)
  obtain ⟨N, hN⟩ := exists_nat_gt (C / μ.real Z)
  have hn : 0 < (N : ℝ) := (div_nonneg hC hpos.le).trans_lt hN
  let S := {x ∈ K | ((d : ℝ) + 1) * (2 * N : ℝ) ^ d * ‖p x‖ < ‖p w‖}
  have hzs : Z ⊆ S := by
    intro x hx
    have hzero : p x = 0 := not_not.mp hx.1
    exact ⟨hz hx, by simpa [hzero] using norm_pos_iff.mpr hw⟩
  have hsk : S ⊆ K := fun _ hx => hx.1
  have hle : μ.real Z ≤ μ.real S :=
    measureReal_mono hzs ((measure_mono hsk).trans_lt hK.measure_lt_top).ne
  exact (not_le.mpr ((div_lt_iff₀ hpos).mp hN)) ((mul_le_mul_of_nonneg_left hle hn.le).trans
    (h p hp w rfl N (by exact_mod_cast hn)))

theorem reducedWeightIntegral
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (R : Finset E) (a : Submodule ℝ E) (Λ : StrongDual ℝ a)
    (I : Type) [Fintype I] (b : Finset E → I → ℂ)
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure]
    (F : I → Type*) [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
    (Y : Type*) [TopologicalSpace Y] : ReducedWeightIntegralStatement R a Λ I b V μ F Y := by
  intro hR ha hΛ n
  obtain ⟨B, hB⟩ := (logarithmicWeight R a hR ha Λ hΛ).2 I b
  refine ⟨B, ?_⟩
  intro d p hp hd hw A hA K U hK hU hUK v
  let g := fun (j : Fin n → I) (y : Y) (x : V) =>
    A y x * (∏ k, Real.log ‖p y (j k) x‖ : ℝ)
  have hg (j : Fin n → I) : (∀ y, IntegrableOn (g j y) U μ) ∧
      Continuous (fun y => ∫ x in U, g j y x ∂μ) :=
    polynomialLogIntegral V μ (Fin n) (fun k => F (j k)) Y d
      (fun y k => p y (j k)) (fun k => hp (j k)) (fun y k => hd y (j k))
      (fun y k => hw y (j k)) A hA K U hK hU hUK
  have hv (y : Y) : v y = fun x => ∑ j : Fin n → I, B j * g j y x := by
    funext x
    simp only [v, g, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
  have hi (y : Y) (j : Fin n → I) : Integrable (fun x => B j * g j y x) (μ.restrict U) :=
    ((hg j).1 y).const_mul _
  have hiv (y : Y) : IntegrableOn (v y) U μ := by
    rw [hv]
    exact integrable_finsetSum _ (fun j _ => hi y j)
  have hc : Continuous (fun y => ∫ x in U, v y x ∂μ) := by
    have he (y : Y) : (∫ x in U, v y x ∂μ) = ∑ j, B j * ∫ x in U, g j y x ∂μ := by
      rw [hv, integral_finsetSum _ (fun j _ => hi y j)]
      exact Finset.sum_congr rfl fun j _ => integral_const_mul _ _
    simp_rw [he]
    exact continuous_finsetSum _ fun j _ => continuous_const.mul (hg j).2
  refine ⟨hiv, hc, ?_⟩
  intro S w h
  have he (y : Y) (hy : y ∈ S) : (fun x => A y x * w y x) =ᵐ[μ.restrict U] v y := by
    have hn : ∀ᵐ x ∂μ.restrict U, ∀ i, p y i x ≠ 0 :=
      ae_all_iff.mpr fun i => ae_nonzero_poly μ (hd y i) (hw y i) hK hU hUK
    filter_upwards [hn, ae_restrict_mem hU] with x hx hxu
    obtain ⟨c, hc', hline, hw'⟩ := h y hy x hxu hx
    rw [hw', hB (fun i => Real.log ‖p y i x‖) c hc' hline]
  refine ⟨fun y hy => ⟨(hiv y).congr (he y hy).symm, he y hy⟩, fun y₀ => ?_⟩
  refine ((hc.tendsto y₀).mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact integral_congr_ae (he y hy).symm

end Langlands.Stabilization.Local.WeightedReal
