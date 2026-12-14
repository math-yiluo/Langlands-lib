import Langlands.Global.HermitianGraphHeight

/-! # A summability criterion for symmetric graph decay -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096

open Module Set NumberField Filter Topology
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution
open scoped TensorProduct Langlands.Shimura.AlgebraInvolution

namespace Langlands.Global.WeilSiegel

section Dyadic

variable {I : Type*} (P : ℝ → I → Prop) (n : ℕ) (f : I → ℂ) (M C : ℝ)

/-- The extra factor of `r^n` pays for summation over dyadic shells. -/
theorem sum_le_of_graph_decay (hn : 0 < n) (hM : 0 ≤ M) (hC : 0 ≤ C)
    (hc : ∀ r : ℝ, 1 ≤ r → ∀ F : Finset I, (∀ t ∈ F, P r t) → (F.card : ℝ) ≤ M * r ^ (8 * n))
    (hu : ∀ t, ‖f t‖ ≤ C) (hd : ∀ r : ℝ, 1 ≤ r → ∀ t, ¬ P r t → ‖f t‖ * r ^ (9 * n) ≤ C)
    (F : Finset I) : ∑ t ∈ F, ‖f t‖ ≤ 3 * (M * 2 ^ (8 * n) * C) := by
  classical
  let S := fun k : ℕ => F.filter (P (2 ^ k))
  let D := M * 2 ^ (8 * n) * C
  have hD : 0 ≤ D := by unfold D; positivity
  have count (k : ℕ) : ((S k).card : ℝ) ≤ M * (2 ^ k) ^ (8 * n) :=
    hc _ (one_le_pow₀ (by norm_num)) _ fun _ ht => (Finset.mem_filter.mp ht).2
  have bound (k : ℕ) (t : I) (ht : ¬ P (2 ^ k) t) :
      ‖f t‖ ≤ C / ((2 : ℝ) ^ k) ^ (8 * n + 1) := by
    rw [le_div_iff₀ (by positivity)]
    refine le_trans ?_ (hd (2 ^ k) (one_le_pow₀ (by norm_num)) t ht)
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_pow₀ (by norm_num))
      (by omega)) (norm_nonneg _)
  have shell (k : ℕ) : (∑ t ∈ S k, ‖f t‖) ≤ D * (3 - 2 * (1 / 2 : ℝ) ^ k) := by
    induction k with
    | zero =>
      have h := count 0
      simp only [pow_zero, one_pow, mul_one] at h
      norm_num
      calc
        _ ≤ ∑ _t ∈ S 0, C := Finset.sum_le_sum fun t _ => hu t
        _ = ((S 0).card : ℝ) * C := by simp
        _ ≤ D := mul_le_mul_of_nonneg_right
          (h.trans (le_mul_of_one_le_right hM (one_le_pow₀ (by norm_num)))) hC
    | succ k ih =>
      have hsplit : (∑ t ∈ S (k+1), ‖f t‖) ≤ (∑ t ∈ S k, ‖f t‖) +
          ((S (k+1)).card : ℝ) * (C / (2 ^ k) ^ (8 * n + 1)) := by
        simp only [S, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero, Finset.sum_mul, Finset.sum_filter, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro t _
        by_cases ht : P (2 ^ k) t
        · simp only [ite_eq_left ht]
          split <;> simp
          positivity
        · simp only [ite_eq_right ht, zero_add]
          split <;> simp [bound k t ht]
      refine hsplit.trans ((add_le_add ih (mul_le_mul_of_nonneg_right (count (k+1))
        (by positivity))).trans ?_)
      rw [pow_succ, mul_pow, pow_succ _ (8 * n), pow_succ (1 / 2 : ℝ), div_pow, one_pow]
      unfold D
      apply le_of_eq
      field_simp
      ring
  have hall (k : ℕ) : (∑ t ∈ F, ‖f t‖) ≤ 3 * D + F.card * C * (1 / 2 : ℝ) ^ k := by
    calc
      _ ≤ (∑ t ∈ S k, ‖f t‖) + ∑ _t ∈ F, C * (1 / 2 : ℝ) ^ k := by
        rw [show S k = F.filter (P (2 ^ k)) from rfl, Finset.sum_filter,
          ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro t _
        split
        · exact le_add_of_nonneg_right (by positivity)
        · rename_i ht
          rw [zero_add, div_pow, one_pow, ← mul_div_assoc, mul_one]
          exact (bound k t ht).trans (div_le_div_of_nonneg_left hC (by positivity)
            (le_self_pow₀ (one_le_pow₀ (by norm_num)) (by omega)))
      _ ≤ _ := by
        simp only [Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
        refine add_le_add ?_ le_rfl
        nlinarith [shell k, show 0 ≤ D * (1 / 2 : ℝ) ^ k by positivity]
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (by norm_num)).const_mul ((F.card : ℝ) * C) |>.const_add (3 * D)
  rw [mul_zero, add_zero] at ht
  exact le_of_tendsto_of_tendsto tendsto_const_nhds ht (Eventually.of_forall hall)

end Dyadic

variable {B : Type} [Ring B] [Algebra ℚ B] [Module.Finite ℚ B] (σ : AlgebraInvolution ℚ B)
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : TopologicalSpace Bf := moduleTopology Af Bf

variable (U : AddSubgroup (FiniteAdeles ℚ ⊗[ℚ] B))

/-- The expected decay of a three-coordinate oscillatory integral outside the
set of frequencies admitting a short graph vector. -/
def HasGraphDecay (δ C : ℝ) (f : symmetricFrequency σ → ℂ) : Prop :=
  (∀ t, ‖f t‖ ≤ C) ∧ ∀ r : ℝ, 1 ≤ r → ∀ t, ¬ HasShortGraphVector σ U (δ * r ^ 3) t →
    ‖f t‖ * r ^ (9 * finrank ℝ σ.realSkew) ≤ C

/-- An absolute and uniform series estimate in the division algebra case. -/
theorem summable_of_graph_decay [IsSimpleRing B] (hσ : σ.IsSecondKind)
    (hdiv : ∀ u : B, u ≠ 0 → IsUnit u) (hU : IsCompact (U : Set Bf))
    {δ C : ℝ} (hδ : 0 < δ) (hC : 0 ≤ C)
    (hgap : ∀ x : B, x ≠ 0 → (1 : Af) ⊗ₜ[ℚ] x ∈ U → δ ≤ ‖(1 : ℝ) ⊗ₜ[ℚ] x‖)
    (f : symmetricFrequency σ → ℂ) (hf : HasGraphDecay σ U δ C f) :
    Summable f ∧ (∑' t, ‖f t‖) ≤ 3 * ((3 ^ (4 * finrank ℝ σ.realSkew) +
      3 ^ (3 * finrank ℝ σ.realSkew)) * 2 ^ (8 * finrank ℝ σ.realSkew) * C) := by
  have hn : 0 < finrank ℝ σ.realSkew := by
    have hb : 0 < finrank ℝ A := by rw [finrank_baseChange]; exact finrank_pos
    rw [finrank_real_eq_twice_skew σ hσ] at hb
    omega
  have h := sum_le_of_graph_decay (fun r => HasShortGraphVector σ U (δ * r ^ 3))
    _ f _ C hn (by positivity) hC (fun _ hr => card_shortGraphVectors_le σ U hσ hdiv hU hδ hr hgap)
    hf.1 hf.2
  exact ⟨(summable_of_sum_le (fun _ => norm_nonneg _) h).of_norm,
    Real.tsum_le_of_sum_le (fun _ => norm_nonneg _) h⟩

end Langlands.Global.WeilSiegel
