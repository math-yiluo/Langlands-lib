import Langlands.Analysis.DirectionalDerivativeWord

/-! # Finite seminorm bounds and loss of powers along a curve -/

set_option autoImplicit false
noncomputable section

open Set Filter Topology
open scoped NNReal

namespace Langlands.Analysis.ConeAverage

variable {A I : Type*} {p : I → A → ℝ} {F G : A → ℝ}

/-- An upper bound by a fixed multiple of a finite sum from `p`. -/
def Controlled (p : I → A → ℝ) (F : A → ℝ) : Prop :=
  ∃ (C : ℝ≥0) (n : ℕ) (i : Fin n → I), ∀ a, F a ≤ (C : ℝ) * ∑ k, p (i k) a

lemma Controlled.mono (h : Controlled p F) (e : ∀ a, G a ≤ F a) : Controlled p G := by
  obtain ⟨C,n,i,h⟩ := h
  exact ⟨C,n,i,fun a => (e a).trans (h a)⟩

lemma Controlled.comp {B : Type*} (h : Controlled p F) (g : B → A) :
    Controlled (fun i b => p i (g b)) (fun b => F (g b)) := by
  obtain ⟨C,n,i,h⟩ := h
  exact ⟨C,n,i,fun b => h (g b)⟩

lemma Controlled.mul (h : Controlled p F) (c : ℝ) (hc : 0 ≤ c) :
    Controlled p (fun a => c * F a) := by
  obtain ⟨C,n,i,h⟩ := h
  refine ⟨⟨c,hc⟩ * C,n,i,fun a => ?_⟩
  change c * F a ≤ c * C * _
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h a) hc

lemma Controlled.add (h : Controlled p F) (k : Controlled p G) (hp : ∀ i a, 0 ≤ p i a) :
    Controlled p (fun a => F a + G a) := by
  obtain ⟨C,n,i,h⟩ := h
  obtain ⟨D,m,j,k⟩ := k
  refine ⟨C+D,n+m,Fin.append i j,fun a => ?_⟩
  simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, NNReal.coe_add, mul_add]
  exact add_le_add ((h a).trans (mul_le_mul_of_nonneg_right (by simp)
    (Finset.sum_nonneg fun _ _ => hp _ _))) ((k a).trans
      (mul_le_mul_of_nonneg_right (by simp) (Finset.sum_nonneg fun _ _ => hp _ _)))

lemma controlled_sum {J : Type*} (s : Finset J) (hp : ∀ i a, 0 ≤ p i a)
    (f : J → A → ℝ) (h : ∀ j, Controlled p (f j)) :
    Controlled p (fun a => ∑ j ∈ s, f j a) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0,0,Fin.elim0,by simp⟩
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j).add ih hp

/-- Remove one power from the bound by comparing the function with its value at one. -/
lemma power_loss_step {f : ℝ → ℂ} {n : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (hd : ∀ t ∈ Ioc (0 : ℝ) 1, DifferentiableAt ℝ f t)
    (hb : ∀ t ∈ Ioc (0 : ℝ) 1, t ^ n * ‖deriv f t‖ ≤ C)
    {t : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1) :
    t ^ n * ‖f t‖ ≤ ‖f 1‖ + C := by
  have ht0 := ht.1
  have ht1 := ht.2
  have hsub : Icc t 1 ⊆ Ioc (0 : ℝ) 1 := fun _ hx => ⟨ht0.trans_le hx.1,hx.2⟩
  have he := norm_image_sub_le_of_norm_deriv_le_segment' (a := t) (b := 1)
    (f' := deriv f) (C := C / t ^ n)
    (fun x hx => (hd x (hsub hx)).hasDerivAt.hasDerivWithinAt)
    (fun x hx => (le_div_iff₀' (by positivity)).2 <|
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht0.le hx.1 n) (norm_nonneg _)).trans
      (hb x (hsub (Ico_subset_Icc_self hx)))) 1 (right_mem_Icc.mpr ht1)
  have ha : t ^ n * ‖f 1 - f t‖ ≤ C := by
    apply (le_div_iff₀' (by positivity)).mp
    exact he.trans (mul_le_of_le_one_right (by positivity) (by linarith))
  calc
    _ ≤ t ^ n * (‖f 1‖ + ‖f 1 - f t‖) := mul_le_mul_of_nonneg_left
      (by simpa using norm_sub_le (f 1) (f 1 - f t)) (by positivity)
    _ ≤ _ := by
      rw [mul_add]
      exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ ht0.le ht1)) ha

/-- Common control over the whole half-open parameter interval. -/
def PowerBound (p : I → A → ℝ) (n : ℕ) (H : A → ℝ → ℂ) : Prop :=
  ∃ B, Controlled p B ∧ ∀ a, ∀ t ∈ Ioc (0 : ℝ) 1, t ^ n * ‖H a t‖ ≤ B a

lemma PowerBound.step {n : ℕ} {H : A → ℝ → ℂ} {J : Type*} [Fintype J]
    (hp : ∀ i a, 0 ≤ p i a) (h : PowerBound p (n+1) H)
    (D : J → A → ℝ → ℂ) (hD : ∀ j, PowerBound p (n+1) (D j))
    (hd : ∀ a, ∀ t ∈ Ioc (0 : ℝ) 1,
      HasDerivAt (H a) ((2 * t) • ∑ j, D j a t) t) : PowerBound p n H := by
  obtain ⟨B,hB,h⟩ := h
  unfold PowerBound at hD
  choose L hL he using hD
  refine ⟨_,hB.add ((controlled_sum Finset.univ hp L hL).mul 2 (by norm_num)) hp, fun a t ht => ?_⟩
  have ha : ‖H a 1‖ ≤ B a := by simpa using h a 1 (by simp)
  have hL0 (j : J) : 0 ≤ L j a := by
    have hl : ‖D j a 1‖ ≤ L j a := by simpa using he j a 1 (by simp)
    exact (norm_nonneg _).trans hl
  refine (power_loss_step (f := H a) (n := n) (C := 2 * ∑ j, L j a)
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun j _ => hL0 j))
    (fun s hs => (hd a s hs).differentiableAt) ?_ ht).trans (add_le_add_left ha _)
  intro s hs
  have hs0 := hs.1
  rw [(hd a s hs).deriv, norm_smul, Real.norm_of_nonneg (by positivity)]
  calc
    _ = 2 * (s ^ (n + 1) * ‖∑ j, D j a s‖) := by ring
    _ ≤ 2 * (s ^ (n + 1) * ∑ j, ‖D j a s‖) := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => he j a s hs) (by norm_num)

lemma PowerBound.at_zero {H : A → ℝ → ℂ} (h : PowerBound p 0 H)
    (hc : ∀ a, ContinuousAt (H a) 0) : Controlled p (fun a => ‖H a 0‖) := by
  obtain ⟨B,hB,h⟩ := h
  refine hB.mono fun a => le_of_tendsto ((hc a).norm.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))) ?_
  filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
  simpa using h a t ht

end Langlands.Analysis.ConeAverage
