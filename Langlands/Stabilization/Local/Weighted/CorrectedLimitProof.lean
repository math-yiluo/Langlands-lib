import Langlands.Stabilization.Local.Weighted.CorrectedLimitStatement
import Langlands.Stabilization.Local.Weighted.TwistedCorrectionProof

/-! # Comparison of the scaled limit with ordinary induced values -/

open Classical Filter Topology Langlands.GMFamily Langlands.Endoscopy.Weighted.LogGerm

universe u v

namespace Langlands.Stabilization.Local.Weighted

private lemma exchange {ι : Type*} [PartialOrder ι] (S : Finset ι)
    (r c J : ι → ℂ) (w : ι → ι → ℂ)
    (h : ∀ L ∈ S, r L = ∑ K ∈ S with L ≤ K, c K * w K L) :
    ∑ L ∈ S, r L * J L = ∑ K ∈ S, c K * ∑ L ∈ S with L ≤ K, w K L * J L := by
  calc
    _ = ∑ L ∈ S, ∑ K ∈ S, if L ≤ K then c K * (w K L * J L) else 0 := by
      refine Finset.sum_congr rfl fun L hL => ?_
      rw [h L hL, Finset.sum_mul, ← Finset.sum_filter]
      simp only [mul_assoc]
    _ = _ := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun K _ => ?_
      rw [← Finset.sum_filter, Finset.mul_sum]

private lemma estimate {ι A : Type*} (S : Finset ι) (c y : ι → ℂ) (g : A → ι → ℂ)
    (f : A → ℂ) (d : A → ℝ) (s : ℝ) (l : Filter A)
    (hf : ∀ᶠ t in l, f t = ∑ K ∈ S, c K * g t K) (hd : ∀ᶠ t in l, 0 ≤ d t)
    (h : ∀ K ∈ S, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l, ‖y K - g t K‖ ≤ C * d t ^ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in l, ‖(∑ K ∈ S, c K * y K) - f t‖ ≤ C * d t ^ s := by
  choose! C hC hbound using h
  let B := ∑ K ∈ S, ‖c K‖ * C K
  have hB : 0 ≤ B := Finset.sum_nonneg fun K hK =>
    mul_nonneg (norm_nonneg _) (hC K hK).le
  refine ⟨1 + B, by positivity, ?_⟩
  filter_upwards [hf, hd, (Finset.eventually_all S).mpr hbound] with t ht hdt hbt
  rw [ht, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ K ∈ S, ‖c K * y K - c K * g t K‖ := norm_sum_le _ _
    _ ≤ B * d t ^ s := by
      unfold B
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun K hK => ?_
      rw [← mul_sub, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hbt K hK) (norm_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
      (Real.rpow_nonneg hdt _)

private lemma convergence {A : Type*} {f : A → ℂ} {l : Filter A} {y : ℂ}
    {d : A → ℝ} {s C : ℝ} (hs : 0 < s) (hd : Tendsto d l (𝓝 0))
    (h : ∀ᶠ t in l, ‖y - f t‖ ≤ C * d t ^ s) : Tendsto f l (𝓝 y) := by
  have hz : Tendsto (fun t => C * d t ^ s) l (𝓝 0) := by
    simpa only [Real.zero_rpow hs.ne', mul_zero] using
      (hd.rpow_const (Or.inr hs.le)).const_mul C
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [h] with t ht
  rw [norm_sub_rev]
  exact ht

/-- The finite comparison of II.1.9(4)–(6) preserves the exponent of II.1.7(12). -/
theorem correctedLimitComparison : CorrectedLimitComparison.{u, v} := by
  intro F _ _ _ _ _ I _ E _ _ _ R a T U ρ τ χ w J J₀ d s X D l r c c₁
    hn hc hs hp hpos hd hnn hJ y
  obtain ⟨hnb, hreg⟩ := (twistedCorrectionRegularity F R a T U ρ τ χ).2.2 hn hc hs
  have he : ∀ᶠ t in l, correctedSum R a r J t =
      ∑ K ∈ leviSpaces R a, leviCorrection R a K c₁ * inducedSum R a w J t K := by
    filter_upwards [hp, hreg] with t ht hct
    have hct' : c t = c₁ := hct
    rw [hct'] at ht
    exact exchange (leviSpaces R a) (fun L => leviCorrection R a L (r t))
      (fun K => leviCorrection R a K c₁) (J t) (w t) ht
  obtain ⟨C, hC, hest⟩ := estimate (leviSpaces R a) (fun K => leviCorrection R a K c₁)
    J₀ (inducedSum R a w J) (correctedSum R a r J) d s l he hnn hJ
  have ht : Tendsto (correctedSum R a r J) l (𝓝 y) := convergence hpos hd hest
  let : l.NeBot := hnb
  exact ⟨hnb, ht, ht.limUnder_eq, C, hC, hest⟩

end Langlands.Stabilization.Local.Weighted
