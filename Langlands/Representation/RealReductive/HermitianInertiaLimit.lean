import Langlands.Representation.RealReductive.HermitianInertiaContinuity

/-! # Inertia from diagonal limits of Gram matrices -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.Zuckerman

open Module Filter
open scoped ComplexConjugate _root_.Topology

variable {I : Type*} [Fintype I] {X : Type*} {V : X → Type*}
    [∀ t, AddCommGroup (V t)] [∀ t, Module ℂ (V t)]
    (B : ∀ t, V t →ₗ[ℂ] V t →ₗ⋆[ℂ] ℂ) (v : ∀ t, I → V t)
    (l : Filter X) (M : I → I → ℂ) (ε : I → ℤ)

/-- The limiting diagonal has the indicated signs and mixed terms vanish. -/
def SignedDiagonal : Prop :=
  (∀ i, ε i = 1 ∨ ε i = -1) ∧ (∀ i, 0 < ε i * (M i i).re) ∧
    ∀ i j, i ≠ j → M i j = 0

theorem definiteGram_of_diagonal (a : ℝ) (hp : ∀ i, 0 < a * (M i i).re)
    (hz : ∀ i j, i ≠ j → M i j = 0) : DefiniteGram a M := by
  classical
  intro c hc
  have he (i) : ∑ j, c i * (conj (c j) * M i j) = (Complex.normSq (c i) : ℂ) * M i i := by
    rw [Finset.sum_eq_single i, ← mul_assoc, Complex.mul_conj]
    · intro j _ hj
      rw [hz i j (Ne.symm hj), mul_zero, mul_zero]
    · simp
  simp only [he, Complex.re_sum, Finset.mul_sum, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  have hn : ∃ i, c i ≠ 0 := by
    by_contra! h
    rw [show c = 0 from funext h, norm_zero] at hc
    exact zero_ne_one hc
  obtain ⟨i, hi⟩ := hn
  apply Finset.sum_pos'
  · intro j _
    rw [mul_left_comm]
    exact mul_nonneg (Complex.normSq_nonneg _) (hp j).le
  · exact ⟨i, Finset.mem_univ _, by rw [mul_left_comm]; exact mul_pos (Complex.normSq_pos.mpr hi) (hp i)⟩

variable (hM : SignedDiagonal M ε) (hlim : ∀ i j, Tendsto (fun t => B t (v t i) (v t j)) l (𝓝 (M i j)))
    (hd : ∀ t, finrank ℂ (V t) = Fintype.card I)

include hM hlim hd in
theorem eventually_positiveBound_diagonal (a : ℤ) (ha : a = 1 ∨ a = -1) :
    ∀ᶠ t in l, PositiveBound (fun x => a * (B t x x).re) (a * ∑ i, ε i) := by
  classical
  let J := {i : I // ε i = a}
  have h : DefiniteGram a (fun i j : J => M i.val j.val) :=
    definiteGram_of_diagonal _ _ (fun i => by simpa only [i.property] using hM.2.1 i.val)
      (fun i j hij => hM.2.2 _ _ (fun he => hij (Subtype.ext he)))
  have ht : Tendsto (fun t => fun i j : J => B t (v t i.val) (v t j.val)) l
      (𝓝 (fun i j => M i.val j.val)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr fun j => hlim _ _
  filter_upwards [ht ((isOpen_definiteGram a).mem_nhds h)] with t ht'
  refine positiveBound_of_definiteGram _ (B t) (fun i : J => v t i.val) ht' _ ?_
  have he (i) : a * ε i = 2 * (if ε i = a then 1 else 0) - 1 := by
    rcases ha with rfl | rfl <;> rcases hM.1 i with hi | hi <;> norm_num [hi]
  rw [hd, Finset.mul_sum]
  simp only [he, Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, J, Fintype.card_subtype, le_refl]

include hM hlim hd in
theorem eventually_inertia_diagonal : ∀ᶠ t in l, HasInertia (B t) (∑ i, ε i) := by
  have hp := eventually_positiveBound_diagonal B v l M ε hM hlim hd 1 (.inl rfl)
  have hn := eventually_positiveBound_diagonal B v l M ε hM hlim hd (-1) (.inr rfl)
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul] at hp hn
  exact hp.and hn

end Langlands.RealReductive.Zuckerman
