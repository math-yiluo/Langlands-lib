import Langlands.Global.GeneralLinearResidualGramDifferences

/-! # Diagonal growth tests after eliminating separated Gram kernels -/
noncomputable section
open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Langlands.Global.GeneralLinearResidual
variable {b : ℕ} {s : Fin b → ℂ} {k : Fin b} {a r : ℝ}
local notation "Y" => (Fin b → ℝ)
local notation "K" => ((Fin b → ℝ) → (Fin b → ℝ) → ℂ)

def heightStep (k : Fin b) (t : ℝ) : Y := Pi.single k t

/-- Kernels of exponential growth at most `r` under simultaneous translation
by `-a t` in slot `k`, with a separate constant at each starting point. -/
def gramGrowth (k : Fin b) (a r : ℝ) : Submodule ℂ K where
  carrier := {G | ∀ y z, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
    ‖G (y + heightStep k (-a * t)) (z + heightStep k (-a * t))‖ ≤ M * Real.exp (r * t)}
  zero_mem' := fun y z => ⟨0, le_rfl, fun _ _ => by simp⟩
  add_mem' := by
    intro G H hG hH y z
    obtain ⟨M, hm, h⟩ := hG y z
    obtain ⟨N, hn, g⟩ := hH y z
    refine ⟨M + N, add_nonneg hm hn, fun t ht => ?_⟩
    rw [add_mul, Pi.add_apply, Pi.add_apply]
    exact (norm_add_le _ _).trans (add_le_add (h t ht) (g t ht))
  smul_mem' := by
    intro c G hG y z
    obtain ⟨M, hm, h⟩ := hG y z
    refine ⟨‖c‖ * M, by positivity, fun t ht => ?_⟩
    rw [Pi.smul_apply, Pi.smul_apply, norm_smul, mul_assoc]
    exact mul_le_mul_of_nonneg_left (h t ht) (norm_nonneg _)

theorem mem_gramGrowth {G : K} : G ∈ gramGrowth k a r ↔
    ∀ y z, ∃ M : ℝ, 0 ≤ M ∧ ∀ t : ℝ, 0 ≤ t →
      ‖G (y + heightStep k (-a * t)) (z + heightStep k (-a * t))‖ ≤ M * Real.exp (r * t) := Iff.rfl

theorem gramGrowth_translate {G : K} (h : G ∈ gramGrowth k a r) (u v : Y) :
    (fun y z => G (y + u) (z + v)) ∈ gramGrowth k a r := by
  rw [mem_gramGrowth] at h ⊢
  intro y z
  obtain ⟨M, hm, H⟩ := h (y + u) (z + v)
  refine ⟨M, hm, fun t ht => ?_⟩
  rw [add_right_comm y _ u, add_right_comm z _ v]
  exact H t ht

theorem gramGrowth_difference {G : K} (h : G ∈ gramGrowth k a r) (u : Y) (c : ℂ) :
    gramDifference u c G ∈ gramGrowth k a r := by
  let W := gramGrowth k a r
  have hw := W.sub_mem (W.sub_mem (gramGrowth_translate h u u)
    (W.smul_mem (conj c) (gramGrowth_translate h 0 u))) (W.smul_mem c
      (W.sub_mem (gramGrowth_translate h u 0) (W.smul_mem (conj c) h)))
  simp only [add_zero] at hw
  exact hw

/-- Allow also finite sums that can be eliminated at the specified exponent. -/
def evaluatedGramGrowth (s : Fin b → ℂ) (k : Fin b) (a r : ℝ) : Submodule ℂ K :=
  gramGrowth k a r ⊔ Submodule.span ℂ (Set.range fun g : {g : K // HasSeparatingShift s g} => g.val)

theorem gramGrowth_le_evaluated (s : Fin b → ℂ) : gramGrowth k a r ≤ evaluatedGramGrowth s k a r :=
  le_sup_left

theorem HasSeparatingShift.growth {G : K} (h : HasSeparatingShift s G) (k : Fin b) (a r : ℝ) :
    G ∈ evaluatedGramGrowth s k a r :=
  (le_sup_right : Submodule.span ℂ
    (Set.range fun g : {g : K // HasSeparatingShift s g} => g.val) ≤ evaluatedGramGrowth s k a r)
      (Submodule.subset_span ⟨⟨G, h⟩, rfl⟩)

private theorem exp_slope_le {M x : ℝ} (hM : 0 ≤ M)
    (h : ∀ t : ℝ, 0 ≤ t → Real.exp (x * t) ≤ M * Real.exp (r * t)) : x ≤ r := by
  by_contra! hn
  let t := M / (x - r)
  have ht : 0 ≤ t := div_nonneg hM (sub_nonneg.mpr hn.le)
  have he : Real.exp ((x - r) * t) ≤ M := by
    rw [sub_mul, Real.exp_sub, div_le_iff₀ (Real.exp_pos _)]
    exact h t ht
  rw [show (x - r) * t = M from mul_div_cancel₀ _ (sub_ne_zero.mpr hn.ne')] at he
  linarith [Real.add_one_le_exp M]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem slope_le_of_gramGrowth {v : Y → E} (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) ∈ gramGrowth k a r) : 2 * a * (s k).re ≤ r := by
  obtain ⟨M, hm, H⟩ := mem_gramGrowth.mp hG 0 0
  apply exp_slope_le (M := ‖w‖ ^ 2 * M) (by positivity)
  intro t ht
  let u : Y := heightStep k (-a * t)
  have h : ‖v u‖ ^ 2 ≤ M * Real.exp (r * t) := by
    simpa only [zero_add, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg _), u] using H t ht
  have he : Real.exp (2 * a * (s k).re * t) = ‖⟪w, v u⟫_ℂ‖ ^ 2 := by
    rw [hp, heightShiftCharacter, Complex.norm_exp, sq, ← Real.exp_add]
    congr 1
    simp [u, heightStep, Pi.single_apply, apply_ite Complex.ofReal, mul_ite]
    ring
  rw [he, mul_assoc]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm _ _) 2).trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private theorem slope_le_of_finite_shifts {ι : Type*} (I : Finset ι) (J : ι → K)
    (hJ : ∀ i ∈ I, HasSeparatingShift s (J i)) (v : Y → E) (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) - ∑ i ∈ I, J i ∈ gramGrowth k a r) : 2 * a * (s k).re ≤ r := by
  classical
  induction I using Finset.induction_on generalizing J v w with
  | empty =>
    rw [Finset.sum_empty, sub_zero] at hG
    exact slope_le_of_gramGrowth w hp hG
  | @insert i I hi ih =>
    obtain ⟨u, c, hn, he⟩ := (hJ i (Finset.mem_insert_self _ _)).kill
    refine ih (fun j => gramDifference u c (J j))
      (fun j hj => (hJ j (Finset.mem_insert_of_mem hj)).difference u c)
      (fun y => v (y + u) - c • v y) (conj ((heightShiftCharacter u s - c)⁻¹) • w) ?_ ?_
    · intro y
      rw [inner_smul_left, starRingEnd_self_apply, inner_sub_right, inner_smul_right, hp, hp,
        heightShiftCharacter_add, Pi.mul_apply, mul_comm (heightShiftCharacter y s), ← sub_mul,
        inv_mul_cancel_left₀ (sub_ne_zero.mpr hn)]
    · have h := gramGrowth_difference hG u c
      rw [Finset.sum_insert hi, map_sub, map_add, he, zero_add, map_sum, gramDifference_inner] at h
      exact h

theorem slope_le_of_evaluatedGramGrowth {v : Y → E} (w : E)
    (hp : ∀ y, ⟪w, v y⟫_ℂ = heightShiftCharacter y s)
    (hG : (fun y z => ⟪v y, v z⟫_ℂ) ∈ evaluatedGramGrowth s k a r) : 2 * a * (s k).re ≤ r := by
  obtain ⟨B, hB, L, hL, he⟩ := Submodule.mem_sup.mp hG
  obtain ⟨c, rfl⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hL
  let J (g : {g : K // HasSeparatingShift s g}) := c g • g.val
  refine slope_le_of_finite_shifts c.support J (fun g _ => g.property.smul (c g)) v w hp ?_
  rw [← he]
  change B + (∑ g ∈ c.support, J g) - _ ∈ _
  rwa [add_sub_cancel_right]

end Langlands.Global.GeneralLinearResidual
