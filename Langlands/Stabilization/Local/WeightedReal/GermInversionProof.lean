import Langlands.Stabilization.Local.WeightedReal.GermInversion
import Langlands.Stabilization.Local.WeightedReal.LogGermsProof

/-! # Proof of logarithmic inversion and regrouping -/

noncomputable section

open Classical Langlands.GMFamily Module
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal.LogGerms

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {R : Finset E} {a : Submodule ℝ E}
  (r : Submodule ℝ E → Submodule ℝ E → logFunctions R a)

private lemma first_entry : inverseRow R a r a = 1 := by
  rw [inverseRow, ite_eq_left rfl]

private lemma convolution (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hr : ∀ L ∈ leviSpaces R a, r L L = 1) (K : Submodule ℝ E) (hK : K ∈ leviSpaces R a) :
    (∑ L ∈ leviSpaces R a, if K ≤ L then inverseRow R a r L * r L K else 0) =
      if K = a then 1 else 0 := by
  have split (L : Submodule ℝ E) :
      (if K ≤ L then inverseRow R a r L * r L K else 0) =
        (if K = L then inverseRow R a r K else 0) +
          (if K < L then inverseRow R a r L * r L K else 0) := by
    by_cases h : K = L
    · subst L
      simp [hr K hK]
    simp [h, lt_iff_le_and_ne]
  simp only [split, Finset.sum_add_distrib, Finset.sum_ite_eq, hK, ite_true]
  by_cases h : K = a
  · subst K
    rw [first_entry, ite_eq_left rfl]
    have hz : (∑ L ∈ leviSpaces R a, if a < L then inverseRow R a r L * r L a else 0) = 0 := by
      refine Finset.sum_eq_zero fun L hL => ite_eq_right ?_
      exact not_lt_of_ge ((mem_leviSpaces_iff hR ha L).mp hL).1
    rw [hz, add_zero]
  · rw [ite_eq_right h, inverseRow, ite_eq_right h]
    simp only [dite_eq_ite, neg_add_cancel]

private lemma signed_column (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hr : ∀ L ∈ leviSpaces R a, r L L = 1) (K : Submodule ℝ E) (hK : K ∈ leviSpaces R a)
    (H : regular R a) (z : ℂ) :
    (∑ L ∈ leviSpaces R a, (inverseMultiplier R a r L).val H *
        (if K ≤ L then expansionSign L K * (r L K).val H * z else 0)) =
      if K = a then z else 0 := by
  let ev : logFunctions R a →ₗ[ℂ] ℂ :=
    (LinearMap.proj H).comp (logFunctions R a).toSubmodule.subtype
  calc
    _ = expansionSign a K * ev (∑ L ∈ leviSpaces R a,
        if K ≤ L then inverseRow R a r L * r L K else 0) * z := by
      rw [map_sum, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun L hL => ?_
      by_cases h : K ≤ L
      · rw [ite_eq_left h, ite_eq_left h]
        have hl := Submodule.finrank_mono ((mem_leviSpaces_iff hR ha L).mp hL).1
        have hk := Submodule.finrank_mono h
        have hs : expansionSign a K = expansionSign a L * expansionSign L K := by
          unfold expansionSign
          rw [← pow_add, show finrank ℝ a - finrank ℝ L + (finrank ℝ L - finrank ℝ K) =
            finrank ℝ a - finrank ℝ K by omega]
        rw [hs]
        change expansionSign a L * (inverseRow R a r L).val H *
            (expansionSign L K * (r L K).val H * z) =
          expansionSign a L * expansionSign L K * ((inverseRow R a r L).val H * (r L K).val H) * z
        ring
      · rw [ite_eq_right h, ite_eq_right h, map_zero, mul_zero, mul_zero, zero_mul]
    _ = _ := by
      rw [convolution r hR ha hr K hK]
      by_cases h : K = a
      · subst K
        have hone : ev 1 = 1 := rfl
        simp [hone, expansionSign]
      · simp [h]

private lemma exact_expansion (hR : IsRootSet R) (ha : IsLeviSpace R a)
    (hr : ∀ L ∈ leviSpaces R a, r L L = 1) (c : Submodule ℝ E → ℂ) (H : regular R a) :
    ∑ L ∈ leviSpaces R a, (inverseMultiplier R a r L).val H * signedExpansion R a r L c H = c a := by
  simp only [signedExpansion, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmem : a ∈ leviSpaces R a := (mem_leviSpaces_iff hR ha a).mpr ⟨le_rfl, ha⟩
  refine Eq.trans (Finset.sum_congr rfl (fun K hK => signed_column r hR ha hr K hK H (c K))) ?_
  simp [hmem]

private lemma sum_representatives {ι : Type*} (s : Finset ι) (L : Submodule ℝ E)
    (v : ι → Submodule ℝ E → ℂ) (c : Submodule ℝ E → ℂ)
    (hv : ∀ K ∈ leviSpaces R a, K ≤ L → ∑ i ∈ s, v i K = c K) (H : regular R a) :
    ∑ i ∈ s, signedExpansion R a r L (v i) H = signedExpansion R a r L c H := by
  unfold signedExpansion
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun K hK => ?_
  by_cases h : K ≤ L
  · simp only [ite_eq_left h, ← Finset.mul_sum, hv K hK h]
  · simp [h]

private lemma weak_sum {ι : Type*} (s : Finset ι) (f g : ι → regular R a → ℂ)
    (h : ∀ i ∈ s, WeaklyEquivalent R a (f i) (g i)) :
    WeaklyEquivalent R a (fun H => ∑ i ∈ s, f i H) (fun H => ∑ i ∈ s, g i H) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty, WeaklyEquivalent, sub_self]
    exact ⟨1, one_pos, fun _ _ => Asymptotics.isBigO_zero _ _⟩
  | @insert i t hi ih =>
    have h₁ := h i (Finset.mem_insert_self i t)
    have h₂ := ih fun j hj => h j (Finset.mem_insert_of_mem hj)
    simp only [WeaklyEquivalent, Finset.sum_insert hi] at h₁ h₂ ⊢
    convert h₁.add h₂ using 1
    funext H
    simp only [Pi.sub_apply, Pi.add_apply]
    ring

private lemma weak_mul (m : logFunctions R a) (f g : regular R a → ℂ)
    (h : WeaklyEquivalent R a f g) :
    WeaklyEquivalent R a (fun H => m.val H * f H) (fun H => m.val H * g H) := by
  unfold WeaklyEquivalent
  convert logProduct R a (f - g) m h using 1
  funext H
  simp only [Pi.mul_apply, Pi.sub_apply]
  ring

/-- MW V.6.2(4)–(5): the inverse row, the evaluation of the lift and the cancellation of the
regrouped expansions up to weak equivalence. -/
theorem germInversion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (R : Finset E) (a : Submodule ℝ E) : GermInversionStatement R a := by
  intro hR ha r hr
  refine ⟨first_entry r, convolution r hR ha hr, fun _ _ _ _ _ _ => rfl, ?_⟩
  intro ι s F v c hF hv
  have hL (L : Submodule ℝ E) (h : L ∈ leviSpaces R a) :
      WeaklyEquivalent R a (fun H => ∑ i ∈ s L, F L i H) (signedExpansion R a r L c) := by
    have he := weak_sum (s L) (F L) (fun i => signedExpansion R a r L (v L i)) (hF L h)
    simpa only [sum_representatives r (s L) L (v L) c (hv L h)] using he
  have hs := weak_sum (leviSpaces R a)
    (fun L H => (inverseMultiplier R a r L).val H * ∑ i ∈ s L, F L i H)
    (fun L H => (inverseMultiplier R a r L).val H * signedExpansion R a r L c H)
    (fun L h => weak_mul _ _ _ (hL L h))
  simpa only [exact_expansion r hR ha hr c] using hs

end Langlands.Stabilization.Local.WeightedReal.LogGerms
