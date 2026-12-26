import Langlands.Analysis.ThresholdContraction

/-! # A boundary comparison with several exponential modes in each row -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Analysis

variable {I J E P W B : Type*} [Fintype I] [Fintype J]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup P] [InnerProductSpace ℂ P]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
  [NormedAddCommGroup B] [InnerProductSpace ℂ B]

local notation "L" => Fintype.linearCombination ℂ

/-- The complementary Gram matrix is the sum of Cauchy matrices, one for each
boundary threshold. The rate at a zero component can be any positive number. -/
def HasThresholdTailGram (e : I → E) (p : I → P) (w : J → I → W) (b : J → I → B)
    (s : I → ℝ) (q : J → ℝ) (d : J → I → ℝ) : Prop :=
  (∀ i k, ⟪e i, e k⟫_ℂ = ⟪p i, p k⟫_ℂ + ∑ j, ⟪w j i, w j k⟫_ℂ) ∧
  (∀ j, HasCauchyTail (w j) (b j) (d j)) ∧
  (∀ j i, w j i ≠ 0 → s i + d j i ^ 2 = q j) ∧
  (∀ j l, j ≠ l → ∀ i k, ⟪b j i, b l k⟫_ℂ = 0)

namespace HasThresholdTailGram

variable {e : I → E} {p : I → P} {w : J → I → W} {b : J → I → B}
  {s : I → ℝ} {q : J → ℝ} {d : J → I → ℝ}
  (h : HasThresholdTailGram e p w b s q d)
local notation "β" => (fun i => ∑ j, b j i)

include h

private theorem split (x y : I → ℂ) :
    ⟪L e x, L e y⟫_ℂ = ⟪L p x, L p y⟫_ℂ + ∑ j, ⟪L (w j) x, L (w j) y⟫_ℂ := by
  simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, h.1, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_comm (s := Finset.univ (α := J))]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private theorem weighted_split (he : Orthonormal ℂ e) (x : I → ℂ) (a : I → ℝ) :
    ∑ i, a i * ‖x i‖ ^ 2 = (⟪L p x, L p (fun i => a i * x i)⟫_ℂ).re +
      ∑ j, (⟪L (w j) x, L (w j) (fun i => a i * x i)⟫_ℂ).re := by
  rw [← Complex.re_sum, ← Complex.add_re, ← h.split, Fintype.linearCombination_apply,
    Fintype.linearCombination_apply, he.inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_left_comm, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
    Complex.ofReal_re]

private theorem norm_split (he : Orthonormal ℂ e) (x : I → ℂ) :
    ∑ i, ‖x i‖ ^ 2 = ‖L p x‖ ^ 2 + ∑ j, ‖L (w j) x‖ ^ 2 := by
  simpa only [one_mul, Complex.ofReal_one, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] using
    h.weighted_split he x (fun _ => 1)

theorem contraction (he : Orthonormal ℂ e) : HasThresholdContraction w s q := by
  refine ⟨fun x => ?_, fun j i hi => ?_⟩
  · rw [h.norm_split he x]
    exact le_add_of_nonneg_left (sq_nonneg _)
  rw [← h.2.2.1 j i hi]
  exact lt_add_of_pos_right _ (sq_pos_of_pos ((h.2.1 j).1 i))

/-- Cancellation of the sum implies cancellation at each threshold. -/
theorem cancel {x : I → ℂ} (hx : L β x = 0) (j : J) : L (b j) x = 0 := by
  classical
  have hsum : L β x = ∑ l, L (b l) x := by
    simp only [Fintype.linearCombination_apply, Finset.smul_sum]
    exact Finset.sum_comm
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  have hz : ⟪L (b j) x, L β x⟫_ℂ = 0 := by rw [hx, inner_zero_right]
  rw [hsum, inner_sum, Finset.sum_eq_single j] at hz
  · exact hz
  · intro l _ hlj
    simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, h.2.2.2 j l hlj.symm, mul_zero, Finset.sum_const_zero]
  · simp

/-- A zero-boundary combination in one channel has tail energy at least its
threshold times its squared norm. -/
theorem tail_energy {x : I → ℂ} (hx : L β x = 0) (j : J) :
    q j * ‖L (w j) x‖ ^ 2 ≤ (⟪L (w j) x, L (w j) (fun i => s i * x i)⟫_ℂ).re := by
  let y (i : I) := d j i * x i
  have hentry (i k : I) : (q j : ℂ) * ⟪w j i, w j k⟫_ℂ +
      d j i * (d j k : ℂ) * ⟪w j i, w j k⟫_ℂ =
      (s k : ℂ) * ⟪w j i, w j k⟫_ℂ + d j k * ⟪b j i, b j k⟫_ℂ := by
    rw [(h.2.1 j).2]
    by_cases hw : w j k = 0
    · simp [hw]
    rw [← h.2.2.1 j k hw, Complex.ofReal_add, Complex.ofReal_pow]
    ring
  have heq : (q j : ℂ) * ⟪L (w j) x, L (w j) x⟫_ℂ + ⟪L (w j) y, L (w j) y⟫_ℂ =
      ⟪L (w j) x, L (w j) (fun i => s i * x i)⟫_ℂ + ⟪L (b j) x, L (b j) y⟫_ℂ := by
    simp only [Fintype.linearCombination_apply, sum_inner, inner_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [inner_smul_left, inner_smul_right, y, map_mul, Complex.conj_ofReal]
    linear_combination (conj (x i) * x k) * hentry i k
  rw [h.cancel hx j, inner_zero_left, add_zero] at heq
  have ha := congrArg Complex.re heq
  simp only [Complex.add_re, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re] at ha
  rw [← ha]
  exact le_add_of_nonneg_right (sq_nonneg _)

variable {R : ℝ} (he : Orthonormal ℂ e) (hR : ∀ i, s i < R)
include he hR

/-- Strict comparison for the compressed spectral pairing. Only the original
spectral values must lie below the cutoff. -/
theorem energy_lt {x : I → ℂ} (hx : L β x = 0) (hne : x ≠ 0) :
    (⟪L p x, L p (fun i => s i * x i)⟫_ℂ).re < R * ‖L p x‖ ^ 2 := by
  have ha := (h.contraction he).weighted_lt hR hne
  simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum] at ha
  rw [h.norm_split he x, h.weighted_split he x s, mul_add] at ha
  have hb := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.tail_energy hx j)
  linarith only [ha, hb]

/-- No projected dimension is lost beyond the rank of the total boundary map. -/
theorem exists_subspace :
    ∃ V : Submodule ℂ P, FiniteDimensional ℂ V ∧
      Module.finrank ℂ (LinearMap.range (L β)) + Module.finrank ℂ V = Fintype.card I ∧
      ∀ v ∈ V, ∃ x : I → ℂ, L β x = 0 ∧ L p x = v ∧
        (⟪v, L p (fun i => s i * x i)⟫_ℂ).re ≤ R * ‖v‖ ^ 2 := by
  let f := (L p).domRestrict (LinearMap.ker (L β))
  refine ⟨LinearMap.range f, inferInstance, ?_, ?_⟩
  · have hf : Function.Injective f := by
      rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
      intro x hx
      change L p x.val = 0 at hx
      apply Subtype.ext
      by_contra hn
      have ht := h.energy_lt he hR (LinearMap.mem_ker.mp x.property) hn
      simp [hx] at ht
    rw [LinearMap.finrank_range_of_inj hf, LinearMap.finrank_range_add_finrank_ker,
      Module.finrank_pi]
  · rintro _ ⟨x, rfl⟩
    have hx := LinearMap.mem_ker.mp x.property
    refine ⟨x.val, hx, rfl, ?_⟩
    change (⟪L p x.val, _⟫_ℂ).re ≤ R * ‖L p x.val‖ ^ 2
    by_cases hn : x.val = 0
    · simp [hn]
    exact (h.energy_lt he hR hx hn).le

end HasThresholdTailGram
end Langlands.Analysis
