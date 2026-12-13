import Langlands.Analysis.ConeAverageParts
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! # A family estimate using bounded residual orders and an integral bound -/

set_option autoImplicit false
noncomputable section

open MeasureTheory Set Topology
open scoped ContDiff Pointwise NNReal

namespace Langlands.Analysis.ConeAverage

variable {V A I : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (μ : Measure V) [μ.IsAddHaarMeasure] {K : Set V} {p : I → A → ℝ}

private theorem density (hi : (interior K).Nonempty) :
    ∃ φ : V → ℂ, ContDiff ℝ ∞ φ ∧ tsupport φ ⊆ K ∧ ∫ y in K, φ y ∂μ = 1 := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨ψ,hψ,hc,hd,hr,hxψ⟩ := exists_contDiff_tsupport_subset (n := ⊤) (mem_interior_iff_mem_nhds.mp hx)
  have hpos : 0 < ∫ y, ψ y ∂μ := hd.continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero
    hc (fun y => (hr (mem_range_self y)).1) (show ψ x ≠ 0 by rw [hxψ]; exact one_ne_zero)
  let r : ℂ := ↑(∫ y, ψ y ∂μ)
  have hr0 : r ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
  refine ⟨fun y => r⁻¹ * (ψ y : ℂ), contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hd),
    (tsupport_comp_subset (g := fun a : ℝ => r⁻¹ * (a : ℂ)) (by simp) ψ).trans hψ, ?_⟩
  rw [integral_const_mul, setIntegral_eq_integral_of_forall_compl_eq_zero, integral_complex_ofReal]
  · exact inv_mul_cancel₀ hr0
  · intro y hy
    rw [image_eq_zero_of_notMem_tsupport (show y ∉ tsupport ψ from mt (@hψ y) hy), Complex.ofReal_zero]

private theorem weighted_bound {c C t M B H : ℝ} {d b q : ℕ} (hd : d ≤ b)
    (hc : 0 < c) (hC : 0 ≤ C) (ht : t ∈ Ioc (0 : ℝ) 1) (hH : 0 ≤ H)
    (h₁ : (t ^ 2) ^ d * H ≤ C * M) (h₂ : (c * t ^ 2) ^ q * M ≤ B) :
    t ^ (2 * (b + q)) * H ≤ ((c ^ q)⁻¹ * C) * B := by
  have ht0 := ht.1
  rw [mul_assoc, le_inv_mul_iff₀ (by positivity), pow_mul, pow_add]
  have hs : (t ^ 2) ^ b * H ≤ C * M := le_trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (sq_nonneg t)
      (pow_le_one₀ ht0.le ht.2) hd) hH) h₁
  calc
    _ = (c * t ^ 2) ^ q * ((t ^ 2) ^ b * H) := by rw [mul_pow]; ring
    _ ≤ (c * t ^ 2) ^ q * (C * M) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ ≤ _ := by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left h₂ hC

/-- Suppose that all words reduce to finite sums of derivatives of bounded
order, with controlled costs. The integral bound may lose an arbitrary fixed
power of the scale. This suffices for bounds on every word at the vertex. -/
theorem estimate {F : A → V → ℂ} {Ω : A → Set V} (hp : ∀ i a, 0 ≤ p i a)
    (hK : IsCompact K) (hi : (interior K).Nonempty)
    (ho : ∀ a, IsOpen (Ω a)) (hf : ∀ a, ContDiffOn ℝ ∞ (F a) (Ω a))
    (ht : ∀ a, ∀ t ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, t ^ 2 • y ∈ Ω a)
    {c : ℝ} (hc : 0 < c) (b q : ℕ) (cost : A → ℝ)
    (hL : ∀ a, ∀ t ∈ Ioc (0 : ℝ) 1, (c * t ^ 2) ^ q *
      (∫ y in t ^ 2 • K, ‖F a y‖ ∂μ) ≤ cost a)
    (hr : ∀ w : List V, ∃ (l : ℕ) (u : Fin l → List V) (_ : ∀ j, (u j).length ≤ b)
      (g : Fin l → A → A), (∀ j, Controlled p (cost ∘ g j)) ∧ ∀ a, ∀ y ∈ Ω a,
        lineDerivWord w (F a) y = ∑ j, lineDerivWord (u j) (F (g j a)) y)
    (word : List V) : Controlled p (fun a => ‖lineDerivWord word (F a) 0‖) := by
  obtain ⟨φ,hφ,hs,hφ1⟩ := density μ hi
  refine controlled_vertex μ hp hK ho hf ht (2 * (b + Module.finrank ℝ V + q)) ?_ hφ hs hφ1 word
  intro w ψ hψ hψK
  obtain ⟨l,u,hu,g,hg,he⟩ := hr w
  choose C hC hA using fun j => avg_word_bound μ hK (u j) hψ hψK
  refine ⟨_,controlled_sum Finset.univ hp _ (fun j => (hg j).mul ((c ^ q)⁻¹ * C j)
    (mul_nonneg (by positivity) (hC j))), ?_⟩
  intro a t ht'
  have htK (a : A) := ht a t ⟨ht'.1.le,ht'.2⟩
  have hs' : avg μ K ψ (lineDerivWord w (F a)) t =
      ∑ j, avg μ K ψ (lineDerivWord (u j) (F (g j a))) t := by
    unfold avg
    rw [← integral_finsetSum]
    · apply setIntegral_congr_fun hK.measurableSet
      intro y hy
      dsimp only
      rw [he a _ (htK a y hy), Finset.mul_sum]
    · intro j _
      exact (hψ.continuous.continuousOn.mul ((contDiffOn_lineDerivWord (ho _) (hf _) _).continuousOn.comp
        (continuous_const.smul continuous_id).continuousOn (htK (g j a)))).integrableOn_compact hK
  dsimp only
  rw [hs']
  have ht0 := ht'.1
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => weighted_bound (Nat.add_le_add_right (hu j) _)
    hc (hC j) ht' (norm_nonneg _) (hA j (ho _) (hf _) t ht0 (htK (g j a))) (hL (g j a) t ht')

/-- Combine controls on a finite cover by summing their nonnegative majorants. -/
theorem controlled_cover {J : Type*} [Fintype J] (hp : ∀ i a, 0 ≤ p i a)
    {H : A → ℝ} (s : J → Set A) (hs : ∀ a, ∃ j, a ∈ s j)
    (h : ∀ j, Controlled (fun i (a : s j) => p i a) (fun a => H a)) : Controlled p H := by
  choose C n i hi using h
  let B (j : J) (a : A) := (C j : ℝ) * ∑ k, p (i j k) a
  refine (controlled_sum Finset.univ hp B (fun j => ⟨C j,n j,i j,fun _ => le_rfl⟩)).mono ?_
  intro a
  obtain ⟨j,hj⟩ := hs a
  exact (hi j ⟨a,hj⟩).trans (Finset.single_le_sum (f := fun k => B k a)
    (fun k _ => mul_nonneg (C k).coe_nonneg (Finset.sum_nonneg fun _ _ => hp _ _))
    (Finset.mem_univ j))

end Langlands.Analysis.ConeAverage
