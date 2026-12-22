import Langlands.Global.GeneralLinearResidualDatumWallRay

/-! # A strict slope bound with logarithmic losses -/
noncomputable section
open Filter
open scoped Topology InnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.Global.GeneralLinearResidual
open Langlands.Analysis Langlands.Automorphic Langlands.Automorphic.DiscreteHeckeIsolation
variable {b : ℕ} {s : Fin b → ℂ} {k : Fin b} {p : ℝ} {d : ℕ}
local notation "Y" => (Fin b → ℝ)
local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)

/-- The smaller time controls the exponential, with a power of the dyadic
scale index allowed in front. The first argument runs ahead of the second. -/
def dyadicGram (k : Fin b) (p : ℝ) (d : ℕ) : Submodule ℂ K where
  carrier := {G | ∀ z, ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, 1 ≤ n → ∀ u t : ℝ, 0 ≤ u → u ≤ t → t ≤ 2 ^ n →
    ‖G (heightStep k (-p * t)) (heightStep k (-p * u) + z)‖ ≤ M * (n : ℝ) ^ d * Real.exp u}
  zero_mem' := fun z => ⟨0, le_rfl, fun _ _ _ _ _ _ _ => by simp⟩
  add_mem' := by
    intro G H hG hH z
    obtain ⟨M, hm, h⟩ := hG z
    obtain ⟨N, hn, g⟩ := hH z
    refine ⟨M + N, add_nonneg hm hn, fun n hn u t hu ht htn => ?_⟩
    rw [add_mul, add_mul, Pi.add_apply, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (h n hn u t hu ht htn) (g n hn u t hu ht htn))
  smul_mem' := by
    intro c G hG z
    obtain ⟨M, hm, h⟩ := hG z
    refine ⟨‖c‖ * M, by positivity, fun n hn u t hu ht htn => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc ‖c‖ M, mul_assoc ‖c‖]
    exact mul_le_mul_of_nonneg_left (h n hn u t hu ht htn) (norm_nonneg _)

theorem dyadicGram_translate (G : K) (h : G ∈ dyadicGram k p d) (v : Y) :
    (fun y z => G y (z + v)) ∈ dyadicGram k p d := by
  intro z
  obtain ⟨M,hm,hM⟩ := h (z + v)
  refine ⟨M,hm,fun n hn u t hu ht htn => ?_⟩
  simpa only [add_assoc] using hM n hn u t hu ht htn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem test_sum_bound {N : ℕ} {w : E} (v : ℕ → E) {A : ℝ}
    (hp : ∀ i, ⟪w,v i⟫_ℂ = 1)
    (hg : ∀ i < N, ∀ j ≤ i, ‖⟪v i,v j⟫_ℂ‖ ≤ (if i = j then A else 0) + A / N) :
    (N : ℝ) ^ 2 ≤ ‖w‖ ^ 2 * (N * (2 * A)) := by
  by_cases hz : N = 0
  · simp [hz]
  have hn : (N : ℝ) ≠ 0 := by exact_mod_cast hz
  let S := ∑ i ∈ Finset.range N, v i
  have hl : (N : ℝ) ≤ ‖w‖ * ‖S‖ := by
    simpa [S, inner_sum, hp] using norm_inner_le_norm (𝕜 := ℂ) w S
  have hs : ‖S‖ ^ 2 ≤ N * (2 * A) := by
    have hself : ‖S‖ ^ 2 = ‖⟪S,S⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
    rw [hself]
    unfold S
    rw [sum_inner]
    simp only [inner_sum]
    apply (norm_sum_le _ _).trans
    rw [show (N : ℝ) * (2 * A) = ∑ _i ∈ Finset.range N, 2 * A by simp]
    apply Finset.sum_le_sum
    intro i hi
    apply (norm_sum_le _ _).trans
    have he : 2 * A = ∑ j ∈ Finset.range N, ((if i = j then A else 0) + A / N) := by
      rw [Finset.sum_add_distrib, Finset.sum_ite_eq, ite_eq_left hi, Finset.sum_const,
        Finset.card_range, nsmul_eq_mul, mul_div_cancel₀ _ hn, two_mul]
    rw [he]
    apply Finset.sum_le_sum
    intro j hj
    rcases le_total j i with h|h
    · exact hg _ (Finset.mem_range.mp hi) _ h
    · rw [norm_inner_symm]
      simpa only [eq_comm (a := i) (b := j)] using hg _ (Finset.mem_range.mp hj) _ h
  exact (pow_le_pow_left₀ (by positivity) hl 2).trans
    (by rw [mul_pow]; exact mul_le_mul_of_nonneg_left hs (by positivity))

private theorem dyadic_decay {n i j : ℕ} (hij : j < i) :
    Real.exp (-(2 * (n : ℝ) * i - 2 * n * j) / 2) ≤ ((2 : ℝ) ^ n)⁻¹ := by
  have h : (j : ℝ) + 1 ≤ i := by exact_mod_cast hij
  rw [← inv_inv (Real.exp _), ← Real.exp_neg]
  apply (inv_le_inv₀ (by positivity) (by positivity)).mpr
  exact le_trans (pow_le_pow_left₀ (by norm_num) (show 2 ≤ Real.exp 1 by linarith [Real.add_one_le_exp 1]) n) (by
    rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr; nlinarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) n)])

theorem strict_of_dyadicGram {v : Y → E} (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) ∈ dyadicGram k p d) : p * (s k).re < 1 / 2 := by
  by_contra! hr
  obtain ⟨M, hm, hM⟩ := hG 0
  let C := ‖w‖ ^ 2 * (2 * (M * 3 ^ d))
  have hlim : Tendsto (fun n : ℕ => C * ((n : ℝ) ^ d / 2 ^ n)) atTop (𝓝 0) := by
    simpa using (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul C
  obtain ⟨n,hn,hsmall⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    (hlim.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  let T (i : ℕ) : ℝ := 2 * n * i
  let y (i : ℕ) := heightStep k (-p * T i)
  let c (i : ℕ) := (heightShiftCharacter (y i) s)⁻¹
  let V (i : ℕ) := c i • v (y i)
  have he (i : ℕ) : ⟪w, V i⟫_ℂ = 1 := by
    unfold V
    rw [inner_smul_right, hp]
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  have hc (i) : ‖c i‖ = Real.exp (-(p * (s k).re) * T i) := by
    unfold c y
    rw [norm_inv, norm_heightShiftCharacter_heightStep, ← Real.exp_neg]
    congr 1
    ring
  let A := M * ((3 * n : ℕ) : ℝ) ^ d
  have ha : 0 ≤ A := by unfold A; positivity
  have hg (i : ℕ) (hi : i < 2 ^ n) (j : ℕ) (hj : j ≤ i) :
      ‖⟪V i,V j⟫_ℂ‖ ≤ (if i = j then A else 0) + A / ((2 ^ n : ℕ) : ℝ) := by
    have ht : T i ≤ 2 ^ (3 * n) := by
      have hi' : (i : ℝ) ≤ 2 ^ n := by exact_mod_cast hi.le
      have hn' : (n : ℝ) ≤ 2 ^ n := by exact_mod_cast (Nat.lt_two_pow_self (n := n)).le
      calc
        T i ≤ 2 ^ n * 2 ^ n * 2 ^ n := by
          unfold T
          gcongr
          exact le_self_pow₀ (by norm_num) (by omega)
        _ = _ := by rw [← pow_add, ← pow_add, show n + n + n = 3 * n by omega]
    have hu : 0 ≤ T j := by unfold T; positivity
    have htu : T j ≤ T i := by unfold T; gcongr
    have h := hM (3 * n) (by omega) _ _ hu htu ht
    rw [add_zero] at h
    change ‖⟪v (y i), v (y j)⟫_ℂ‖ ≤ A * Real.exp (T j) at h
    have h' : ‖⟪V i,V j⟫_ℂ‖ ≤ A * Real.exp (-(T i - T j) / 2) := by
      simp only [V, inner_smul_left, inner_smul_right, norm_mul, Complex.norm_conj, hc]
      apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h (Real.exp_pos _).le)
        (Real.exp_pos _).le).trans
      rw [mul_left_comm (Real.exp _) A, mul_left_comm (Real.exp _) A, ← Real.exp_add, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_left _ ha
      apply Real.exp_le_exp.mpr
      nlinarith [mul_le_mul_of_nonneg_right hr (hu.trans htu), mul_le_mul_of_nonneg_right hr hu]
    apply h'.trans
    rcases hj.eq_or_lt with rfl|hlt
    · simp only [ite_true, sub_self, neg_zero, zero_div, Real.exp_zero, mul_one]
      exact le_add_of_nonneg_right (by positivity)
    · rw [ite_eq_right hlt.ne', zero_add, Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (dyadic_decay hlt) ha
  have hb := test_sum_bound V he hg
  simp only [Nat.cast_pow, Nat.cast_ofNat, A, Nat.cast_mul, mul_pow] at hb
  have hx : 1 ≤ C * ((n : ℝ) ^ d / 2 ^ n) := by
    rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ n)
    unfold C
    linarith only [hb]
  exact hx.not_gt hsmall

end Langlands.Global.GeneralLinearResidual
