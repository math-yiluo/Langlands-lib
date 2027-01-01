import Langlands.Analysis.BoundaryGramComparison
import Langlands.Analysis.ThresholdExpansion
import Mathlib.Combinatorics.Pigeonhole

/-! # A rank-one Green identity and the dimension of bounded-energy combinations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
open scoped InnerProductSpace ComplexConjugate Classical
open Module MeasureTheory
namespace Langlands.Analysis

variable {I E B : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

/-- The boundary pairing obtained by subtracting the two radial equations
at a common threshold. Conjugate rates impose no condition on the Gram entry. -/
def HasRankOneGreenIdentity (v : I → E) (b : I → B) (t : I → ℂ) : Prop :=
  ∀ i j, (conj (t i) ^ 2 - t j ^ 2) * ⟪v i, v j⟫_ℂ =
    (conj (t i) - t j) * ⟪b i, b j⟫_ℂ

namespace HasRankOneGreenIdentity
variable {v : I → E} {b : I → B} {t : I → ℂ} (h : HasRankOneGreenIdentity v b t)

include h in
theorem gram (i j : I) (hne : conj (t i) ≠ t j) :
    ⟪b i, b j⟫_ℂ = (conj (t i) + t j) * ⟪v i, v j⟫_ℂ := by
  apply mul_left_cancel₀ (sub_ne_zero.mpr hne)
  rw [← mul_assoc, mul_comm (conj (t i) - t j) (conj (t i) + t j), ← sq_sub_sq, h i j]

private theorem large_fiber [Fintype I] (c : I → Fin 4) :
    ∃ s : Finset I, Fintype.card I ≤ 4 * s.card ∧ ∃ k : Fin 4, ∀ i ∈ s, c i = k := by
  by_cases h : Fintype.card I = 0
  · exact ⟨∅, by omega, 0, by simp⟩
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card c (n := (Fintype.card I - 1) / 4)
    (by rw [Fintype.card_fin]; omega)
  exact ⟨Finset.univ.filter (fun i => c i = k), by omega, k, fun _ hi => (Finset.mem_filter.mp hi).2⟩

variable [Fintype I]
local notation "L" => Fintype.linearCombination ℂ

private theorem subfamily {s : Finset I} (x : s → ℂ) (u : I → E) :
    L u (∑ i : s, Pi.single i.val (x i)) = L (u ∘ Subtype.val) x := by
  rw [map_sum]
  simp only [Fintype.linearCombination_apply_single]
  rfl

private theorem weighted (v : I → E) (a x : I → ℂ) :
    L (fun i => a i • v i) x = L v (fun i => a i * x i) := by
  simp only [Fintype.linearCombination_apply, smul_smul, mul_comm]

include h in
/-- On at least one quarter of the indices, either the exact boundary identity
holds or the Gram forms are comparable with a real exponential model. -/
private theorem select {R : ℝ} (hi : Function.Injective t) (hb : ∀ i, b i ≠ 0)
    (hp : ∀ i, 0 < (t i).re) (hR : 0 < R) (ht : ∀ i, ‖t i‖ ≤ R) (μ : ℝ) :
    ∃ (s : Finset I) (V : Submodule ℂ E), Fintype.card I ≤ 4 * s.card ∧ FiniteDimensional ℂ V ∧
      s.card ≤ 2 * (finrank ℂ (LinearMap.range (L (b ∘ (Subtype.val : s → I)))) + finrank ℂ V) ∧
      ∀ y ∈ V, ∃ x : s → ℂ, L (b ∘ Subtype.val) x = 0 ∧ L (v ∘ Subtype.val) x = y ∧
        (⟪y, L (v ∘ Subtype.val) (fun i => (μ - t i.val ^ 2) * x i)⟫_ℂ).re ≤
          (μ + (1 + R) ^ 4) * ‖y‖ ^ 2 := by
  obtain ⟨w, hw⟩ := exists_exponentialTails (b := b) hp
  let c (i : I) : Fin 4 := if 0 < (t i).im then 0 else if (t i).im < 0 then 1
    else if ‖w 0 i‖ ≤ ‖v i‖ then 2 else 3
  obtain ⟨s, hs, k, hk⟩ := large_fiber c
  let e : s → I := Subtype.val
  have hke (i : s) : c (e i) = k := hk _ i.property
  have hite : Function.Injective (t ∘ e) := hi.comp Subtype.val_injective
  have hbe : ∀ i : s, (b ∘ e) i ≠ 0 := fun i => hb _
  have hte : ∀ i : s, ‖(t ∘ e) i‖ ≤ R := fun i => ht _
  refine ⟨s, ?_⟩
  simp only [← Fintype.card_coe (s := s)]
  refine (show ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
    Fintype.card s ≤ 2 * (finrank ℂ (LinearMap.range (L (b ∘ e))) + finrank ℂ V) ∧
    ∀ y ∈ V, ∃ x : s → ℂ, L (b ∘ e) x = 0 ∧ L (v ∘ e) x = y ∧
      (⟪y, L (v ∘ e) (fun i => (μ - (t ∘ e) i ^ 2) * x i)⟫_ℂ).re ≤
        (μ + (1 + R) ^ 4) * ‖y‖ ^ 2 from ?_).imp (fun V hv => ⟨by simpa using hs, hv⟩)
  by_cases hn : k = 0 ∨ k = 1
  · have hgram : HasBoundaryGram (v ∘ e) (b ∘ e) (t ∘ e) := by
      intro i j
      apply h.gram
      intro he
      have hai := hke i
      have haj := hke j
      have him := congrArg Complex.im he
      rw [Complex.conj_im] at him
      unfold c at hai haj
      split_ifs at hai haj <;> grind
    exact hgram.exists_subspace hite hbe μ hR hte
  · let d (i : s) := (t (e i)).re
    have he (i : s) : (d i : ℂ) = t (e i) := by
      have hu := hke i
      unfold c at hu
      have hz : (t (e i)).im = 0 := by split_ifs at hu <;> grind
      exact Complex.ext rfl (by rw [hz, Complex.ofReal_im])
    have hre : (fun i : s => (d i : ℂ)) = t ∘ e := funext he
    have hm : HasBoundaryGram (w 0 ∘ e) (b ∘ e) (t ∘ e) := by
      intro i j
      simp only [Function.comp_apply, ← he, Complex.conj_ofReal]
      exact hw.cauchyTail.2 _ _
    have hv (i j : s) (hij : i ≠ j) : ⟪w 0 (e i), w 0 (e j)⟫_ℂ = ⟪v (e i), v (e j)⟫_ℂ := by
      have hc : conj (t (e i)) = t (e i) := by rw [← he, Complex.conj_ofReal]
      have hne : conj (t (e i)) ≠ t (e j) := by rw [hc]; exact hite.ne hij
      have hsum : conj (t (e i)) + t (e j) ≠ 0 := by
        intro hz
        have hzero := congrArg Complex.re hz
        rw [Complex.add_re, Complex.conj_re, Complex.zero_re] at hzero
        linarith [hp (e i), hp (e j)]
      apply mul_left_cancel₀ hsum
      exact (hm i j).symm.trans (h.gram _ _ hne)
    refine hm.exists_subspace_of_comparison hite hbe hR hte ?_ μ
    rw [← hre]
    by_cases hk2 : k = 2
    · left
      apply GramDomination.of_real d hv
      intro i
      have hu := hke i
      unfold c at hu
      change ‖w 0 (e i)‖ ≤ ‖v (e i)‖
      split_ifs at hu <;> grind
    · right
      apply GramDomination.of_real d (fun i j hij => (hv i j hij).symm)
      intro i
      have hu := hke i
      unfold c at hu
      change ‖v (e i)‖ ≤ ‖w 0 (e i)‖
      split_ifs at hu <;> grind

include h in
/-- For distinct rates in the open right half-plane, the Green identity alone
suffices for the shifted energy bound, with no diagonal assumption. -/
theorem exists_subspace {R : ℝ} (hi : Function.Injective t) (hb : ∀ i, b i ≠ 0)
    (hp : ∀ i, 0 < (t i).re) (hR : 0 < R) (ht : ∀ i, ‖t i‖ ≤ R) (μ : ℝ) :
    ∃ V : Submodule ℂ E, FiniteDimensional ℂ V ∧
      Fintype.card I ≤ 8 * (finrank ℂ (LinearMap.range (L b)) + finrank ℂ V) ∧
      ∀ y ∈ V, ∃ x : I → ℂ, L b x = 0 ∧ L v x = y ∧
        (⟪y, L v (fun i => (μ - t i ^ 2) * x i)⟫_ℂ).re ≤
          (μ + (1 + R) ^ 4) * ‖y‖ ^ 2 := by
  obtain ⟨s, V, hs, hV, hdim, hv⟩ := h.select hi hb hp hR ht μ
  refine ⟨V, hV, ?_, fun y hy => ?_⟩
  · have hl : LinearMap.range (L (b ∘ (Subtype.val : s → I))) ≤ LinearMap.range (L b) := by
      rintro _ ⟨x, rfl⟩
      exact ⟨_, subfamily x b⟩
    have hr := Submodule.finrank_mono hl
    omega
  · obtain ⟨x, hx, hvx, hle⟩ := hv y hy
    refine ⟨∑ i : s, Pi.single i.val (x i), (subfamily x b).trans hx, (subfamily x v).trans hvx, ?_⟩
    rw [← weighted v (fun i => μ - t i ^ 2), subfamily]
    rw [← weighted (v ∘ Subtype.val) (fun i : s => μ - t i.val ^ 2)] at hle
    exact hle

end HasRankOneGreenIdentity
end Langlands.Analysis
