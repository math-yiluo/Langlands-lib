import Langlands.Stabilization.Geometric.LevelSetPower
import Langlands.Analysis.LocalSmoothCutoff
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Distribution.ContDiffMapSupportedIn
import Mathlib.Analysis.SpecificLimits.Basic

/-! # Powers of a multiplier annihilating a distribution on a compact set -/

noncomputable section

set_option autoImplicit false

open Filter Function Set TopologicalSpace
open scoped ContDiff Distributions NNReal Topology Nat

universe u

namespace Langlands.Stabilization.Geometric

section Auxiliary

variable {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A continuous complex-linear distribution has finite order on the tests supported in a
fixed compact subset of its domain. -/
private theorem exists_complexCompactOrder_bound {Ω : Opens E} (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ)
    {K : Compacts E} (hK : (K : Set E) ⊆ Ω) :
    ∃ r : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ w₀ : 𝓓_{K}(E, ℂ),
      ‖T (TestFunction.ofSupportedIn hK w₀)‖ ≤
        C * ContDiffMapSupportedIn.supSeminorm ℝ E ℂ ⊤ K r w₀ := by
  let L : 𝓓_{K}(E, ℂ) →L[ℝ] ℂ :=
    (T.restrictScalars ℝ).comp (TestFunction.ofSupportedInCLM ℝ hK)
  let q : Seminorm ℝ 𝓓_{K}(E, ℂ) := (normSeminorm ℝ ℂ).comp L.toLinearMap
  let p := ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ K
  obtain ⟨s, C, -, hq⟩ := Seminorm.bound_of_continuous
    (ContDiffMapSupportedIn.withSeminorms ℝ E ℂ ⊤ K) q (continuous_norm.comp L.continuous)
  let r := s.sup id
  have hp : s.sup p ≤ (Finset.Iic r).sup p := by
    apply Finset.sup_mono
    intro j hj
    exact Finset.mem_Iic.mpr (Finset.le_sup (f := id) hj)
  refine ⟨r, C, C.coe_nonneg, fun w₀ => ?_⟩
  have h := hq w₀
  change ‖T (TestFunction.ofSupportedIn hK w₀)‖ ≤ (C : ℝ) * (s.sup p) w₀ at h
  exact h.trans (mul_le_mul_of_nonneg_left (hp w₀) C.coe_nonneg)

/-- Pointwise bounds on `K` for the derivatives through order `r` bound the corresponding
supremum seminorm. -/
private theorem supSeminorm_le_of_forall {K : Compacts E} {w₀ : 𝓓_{K}(E, ℂ)} {r : ℕ} {M : ℝ}
    (hM : 0 ≤ M) (h : ∀ i ≤ r, ∀ x ∈ (K : Set E), ‖iteratedFDeriv ℝ i w₀ x‖ ≤ M) :
    ContDiffMapSupportedIn.supSeminorm ℝ E ℂ ⊤ K r w₀ ≤ M := by
  show ((Finset.Iic r).sup (ContDiffMapSupportedIn.seminorm ℝ E ℂ ⊤ K)) w₀ ≤ M
  apply Seminorm.finset_sup_apply_le hM
  intro i hi
  exact (ContDiffMapSupportedIn.seminorm_top_le_iff ℝ hM i w₀).mpr
    (h i (Finset.mem_Iic.mp hi))

/-- Finitely many bounded families have a common nonnegative bound. -/
private theorem exists_uniform_bound {X : Type*} (S : Set X) (G : ℕ → X → ℝ)
    (hG : ∀ i, ∃ M, ∀ x ∈ S, G i x ≤ M) (r : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ i ≤ r, ∀ x ∈ S, G i x ≤ M := by
  choose M hM using hG
  refine ⟨∑ j ∈ Finset.range (r + 1), |M j|, Finset.sum_nonneg fun j _ => abs_nonneg _,
    fun i hi x hx => ?_⟩
  calc G i x ≤ M i := hM i x hx
    _ ≤ |M i| := le_abs_self _
    _ ≤ ∑ j ∈ Finset.range (r + 1), |M j| :=
      Finset.single_le_sum (f := fun j => |M j|) (fun j _ => abs_nonneg _)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))

/-- The derivatives through order `r` of a smooth function are bounded on a compact set. -/
private theorem exists_bound_iteratedFDeriv_of_isCompact {u : E → ℂ} (hu : ContDiff ℝ ∞ u)
    {S : Set E} (hS : IsCompact S) (r : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ i ≤ r, ∀ x ∈ S, ‖iteratedFDeriv ℝ i u x‖ ≤ M := by
  apply exists_uniform_bound S (fun i x => ‖iteratedFDeriv ℝ i u x‖)
  intro i
  exact hS.exists_bound_of_continuousOn
    (hu.continuous_iteratedFDeriv (by simp)).continuousOn

end Auxiliary

/-- The derivatives through order `r` of a smooth compactly supported function on `ℂ` are
uniformly bounded. -/
private theorem exists_bound_iteratedFDeriv_of_hasCompactSupport {u : ℂ → ℂ}
    (hu : ContDiff ℝ ∞ u) (hc : HasCompactSupport u) (r : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ i ≤ r, ∀ w, ‖iteratedFDeriv ℝ i u w‖ ≤ M := by
  obtain ⟨M, hM0, hM⟩ := exists_uniform_bound (univ : Set ℂ)
    (fun i w => ‖iteratedFDeriv ℝ i u w‖) (fun i => by
      obtain ⟨M, hM⟩ := (hu.continuous_iteratedFDeriv (by simp)).bounded_above_of_compact_support
        (hc.iteratedFDeriv i)
      exact ⟨M, fun w _ => hM w⟩) r
  exact ⟨M, hM0, fun i hi w => hM i hi w (mem_univ w)⟩

/-- A smooth compactly supported complex function equal to one on the closed unit disc. -/
private theorem exists_unitDisc_cutoff :
    ∃ η : ℂ → ℂ, ContDiff ℝ ∞ η ∧ HasCompactSupport η ∧ ∀ w : ℂ, ‖w‖ ≤ 1 → η w = 1 := by
  let ρ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun w => (ρ w : ℂ), Complex.ofRealCLM.contDiff.comp ρ.contDiff,
    ρ.hasCompactSupport.comp_left Complex.ofReal_zero, fun w hw => ?_⟩
  have hw' : w ∈ Metric.closedBall (0 : ℂ) ρ.rIn := by
    rw [Metric.mem_closedBall, dist_zero_right]
    exact hw
  have h1 : ρ w = 1 := ρ.one_of_mem_closedBall hw'
  simp [h1]

/-- On a fixed compact set one exponent, one more than a compact order of the distribution,
works for every smooth multiplier vanishing on its support. -/
theorem levelSetPower (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (Ω : Opens E) (T : 𝓓(Ω, ℂ) →L[ℂ] ℂ) (K : Compacts E)
    (hK : (K : Set E) ⊆ Ω) : LevelSetPowerStatement E Ω T K hK := by
  obtain ⟨r, C, hC, hT⟩ := exists_complexCompactOrder_bound T hK
  refine ⟨r + 1, fun b hb hvan n hn f hf => ?_⟩
  -- A smooth function on `E` agreeing with `b` on `K`.
  obtain ⟨a, -, haK, -, hc⟩ :=
    Langlands.Analysis.exists_contDiff_cutoff_smul Ω.isOpen K.isCompact hK hb
  set c : E → ℂ := fun x => a x • b x with hc_def
  have hcK : ∀ x ∈ (K : Set E), c x = b x := fun x hx => by
    simp only [hc_def, show a x = 1 from haK hx, one_smul]
  have hfK : ∀ x, x ∉ (K : Set E) → f x = 0 := fun x hx =>
    image_eq_zero_of_notMem_tsupport (fun h => hx (hf h))
  have hsupp : ∀ v : E → ℂ, support (fun x => v x * f x) ⊆ (K : Set E) := by
    intro v x hx
    rw [mem_support] at hx
    by_contra h
    exact hx (by simp [hfK x h])
  -- The multiplied test.
  let gK : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset
    ((hc.pow n).mul f.contDiff) (hsupp fun x => c x ^ n)
  refine ⟨TestFunction.ofSupportedIn hK gK, fun x => ?_, ?_⟩
  · change c x ^ n * f x = b x ^ n * f x
    by_cases hx : x ∈ (K : Set E)
    · rw [hcK x hx]
    · rw [hfK x hx, mul_zero, mul_zero]
  -- The rescaled tests.
  obtain ⟨η, hη, hηc, hη1⟩ := exists_unitDisc_cutoff
  let h : ℂ → ℂ := fun w => w ^ n * η w
  have hh : ContDiff ℝ ∞ h := (contDiff_id.pow n).mul hη
  have hhc : HasCompactSupport h := HasCompactSupport.mul_left (f := fun w : ℂ => w ^ n) hηc
  let H (t : ℕ) : E → ℂ := fun y => ((t : ℂ)⁻¹) ^ n * h ((t : ℂ) * c y)
  have hHs (t : ℕ) : ContDiff ℝ ∞ (H t) :=
    contDiff_const.mul (hh.comp (contDiff_const.mul hc))
  let gt (t : ℕ) : 𝓓_{K}(E, ℂ) := ContDiffMapSupportedIn.of_support_subset
    ((hHs t).mul f.contDiff) (hsupp (H t))
  -- The rescaled tests have the same value.
  have hEq (t : ℕ) (ht : 1 ≤ t) : T (TestFunction.ofSupportedIn hK gK) =
      T (TestFunction.ofSupportedIn hK (gt t)) := by
    have htC : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [← sub_eq_zero, ← map_sub]
    let S : Set E := (K : Set E) ∩ {x | 1 ≤ ‖(t : ℂ) * c x‖}
    have hS : IsClosed S := K.isCompact.isClosed.inter
      (isClosed_le continuous_const (continuous_norm.comp (continuous_const.mul hc.continuous)))
    have hsub : support ⇑(TestFunction.ofSupportedIn hK gK -
        TestFunction.ofSupportedIn hK (gt t)) ⊆ S := by
      intro x hx
      rw [mem_support] at hx
      have hx' : c x ^ n * f x - H t x * f x ≠ 0 := hx
      by_cases hxK : x ∈ (K : Set E)
      · refine ⟨hxK, ?_⟩
        by_contra hlt
        rw [mem_ofPred_eq, not_le] at hlt
        apply hx'
        have h1 : η ((t : ℂ) * c x) = 1 := hη1 _ hlt.le
        simp only [H, h, h1, mul_one]
        rw [← mul_pow, inv_mul_cancel_left₀ htC, sub_self]
      · exact absurd (by rw [hfK x hxK, mul_zero, mul_zero, sub_self]) hx'
    refine hvan _ fun x hx => ?_
    have hxS : x ∈ S := closure_minimal hsub hS hx
    rw [mem_ofPred_eq, ← hcK x hxS.1]
    intro h0
    have h2 := hxS.2
    rw [mem_ofPred_eq, h0, mul_zero, norm_zero] at h2
    exact absurd h2 (by norm_num)
  -- Bounds on derivatives through order `r`.
  obtain ⟨Ch, hCh0, hCh⟩ := exists_bound_iteratedFDeriv_of_hasCompactSupport hh hhc r
  obtain ⟨B, hB0, hB⟩ := exists_bound_iteratedFDeriv_of_isCompact hc K.isCompact r
  obtain ⟨F0, hF00, hF0⟩ := exists_bound_iteratedFDeriv_of_isCompact f.contDiff K.isCompact r
  have hB'1 : (1 : ℝ) ≤ max 1 B := le_max_left _ _
  have hB'0 : (0 : ℝ) ≤ max 1 B := zero_le_one.trans hB'1
  have hHt (t : ℕ) (ht : 1 ≤ t) (x : E) (hx : x ∈ (K : Set E)) (i : ℕ) (hi : i ≤ r) :
      ‖iteratedFDeriv ℝ i (H t) x‖ ≤
        ((t : ℝ)⁻¹) ^ n * (i ! * Ch * ((t : ℝ) * max 1 B) ^ i) := by
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have hcomp : ContDiff ℝ ∞ (fun y => h ((t : ℂ) * c y)) := hh.comp (contDiff_const.mul hc)
    change ‖iteratedFDeriv ℝ i (fun y => ((t : ℂ)⁻¹) ^ n • h ((t : ℂ) * c y)) x‖ ≤ _
    rw [iteratedFDeriv_const_smul_apply' (hcomp.contDiffAt.of_le (by simp)), norm_smul]
    have hnorm : ‖((t : ℂ)⁻¹) ^ n‖ = ((t : ℝ)⁻¹) ^ n := by simp
    rw [hnorm]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [show (fun y => h ((t : ℂ) * c y)) = h ∘ (fun y => (t : ℂ) * c y) from rfl]
    apply norm_iteratedFDeriv_comp_le hh (contDiff_const.mul hc) (by simp) x
    · intro k hk
      exact hCh k (hk.trans hi) _
    · intro k hk1 hki
      change ‖iteratedFDeriv ℝ k (fun y => (t : ℂ) • c y) x‖ ≤ _
      rw [iteratedFDeriv_const_smul_apply' (hc.contDiffAt.of_le (by simp)), norm_smul,
        Complex.norm_natCast]
      calc (t : ℝ) * ‖iteratedFDeriv ℝ k c x‖ ≤ (t : ℝ) * max 1 B :=
            mul_le_mul_of_nonneg_left ((hB k (hki.trans hi) x hx).trans (le_max_right _ _))
              (Nat.cast_nonneg _)
        _ ≤ ((t : ℝ) * max 1 B) ^ k :=
            le_self_pow₀ (one_le_mul_of_one_le_of_one_le htR hB'1) (by omega)
  set X : ℝ := 2 ^ r * r ! * Ch * (max 1 B) ^ r * F0 with hX
  have hX0 : 0 ≤ X := mul_nonneg (mul_nonneg (mul_nonneg (by positivity) hCh0)
    (pow_nonneg hB'0 r)) hF00
  have hgt (t : ℕ) (ht : 1 ≤ t) (x : E) (hx : x ∈ (K : Set E)) (j : ℕ) (hj : j ≤ r) :
      ‖iteratedFDeriv ℝ j (gt t) x‖ ≤ ((r : ℝ) + 1) * X / t := by
    have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le htR
    have htB : 1 ≤ (t : ℝ) * max 1 B := one_le_mul_of_one_le_of_one_le htR hB'1
    change ‖iteratedFDeriv ℝ j (fun y => H t y * f y) x‖ ≤ _
    refine (norm_iteratedFDeriv_mul_le (hHs t) f.contDiff x (by simp)).trans ?_
    have hpow : ((t : ℝ)⁻¹) ^ n * (t : ℝ) ^ r ≤ (t : ℝ)⁻¹ := by
      calc ((t : ℝ)⁻¹) ^ n * (t : ℝ) ^ r ≤ ((t : ℝ)⁻¹) ^ (r + 1) * (t : ℝ) ^ r := by
            apply mul_le_mul_of_nonneg_right _ (by positivity)
            exact pow_le_pow_of_le_one (by positivity) (inv_le_one_of_one_le₀ htR) hn
        _ = (t : ℝ)⁻¹ := by
            rw [pow_succ, mul_right_comm, ← mul_pow, inv_mul_cancel₀ ht0.ne', one_pow, one_mul]
    calc ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (H t) x‖ *
          ‖iteratedFDeriv ℝ (j - i) f x‖
        ≤ ∑ i ∈ Finset.range (j + 1), X * (((t : ℝ)⁻¹) ^ n * (t : ℝ) ^ r) := by
          apply Finset.sum_le_sum
          intro i hi
          have hij : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
          have h1 : (j.choose i : ℝ) ≤ 2 ^ r := by
            exact_mod_cast (Nat.choose_le_two_pow j i).trans
              (Nat.pow_le_pow_right (by norm_num) hj)
          have h4 : (i ! : ℝ) ≤ r ! := by exact_mod_cast Nat.factorial_le (hij.trans hj)
          have h5 : ((t : ℝ) * max 1 B) ^ i ≤ ((t : ℝ) * max 1 B) ^ r :=
            pow_le_pow_right₀ htB (hij.trans hj)
          have hH : ‖iteratedFDeriv ℝ i (H t) x‖ ≤
              ((t : ℝ)⁻¹) ^ n * ((r ! : ℝ) * Ch * ((t : ℝ) * max 1 B) ^ r) :=
            (hHt t ht x hx i (hij.trans hj)).trans (mul_le_mul_of_nonneg_left
              (mul_le_mul (mul_le_mul_of_nonneg_right h4 hCh0) h5 (by positivity)
                (mul_nonneg (by positivity) hCh0)) (by positivity))
          have hf3 := hF0 (j - i) (by omega) x hx
          calc (j.choose i : ℝ) * ‖iteratedFDeriv ℝ i (H t) x‖ * ‖iteratedFDeriv ℝ (j - i) f x‖
              ≤ 2 ^ r * (((t : ℝ)⁻¹) ^ n * ((r ! : ℝ) * Ch * ((t : ℝ) * max 1 B) ^ r)) * F0 :=
                mul_le_mul (mul_le_mul h1 hH (norm_nonneg _) (by positivity)) hf3
                  (norm_nonneg _) (mul_nonneg (by positivity) (mul_nonneg (by positivity)
                    (mul_nonneg (mul_nonneg (by positivity) hCh0)
                      (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) hB'0) _))))
            _ = X * (((t : ℝ)⁻¹) ^ n * (t : ℝ) ^ r) := by
                rw [hX, mul_pow]
                ring
      _ = ((j : ℝ) + 1) * X * (((t : ℝ)⁻¹) ^ n * (t : ℝ) ^ r) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          push_cast
          ring
      _ ≤ ((r : ℝ) + 1) * X * (t : ℝ)⁻¹ := by
          apply mul_le_mul (mul_le_mul_of_nonneg_right _ hX0) hpow (by positivity)
            (mul_nonneg (by positivity) hX0)
          exact_mod_cast Nat.succ_le_succ hj
      _ = ((r : ℝ) + 1) * X / t := by rw [div_eq_mul_inv]
  -- Passage to the limit.
  have hbound (t : ℕ) (ht : 1 ≤ t) :
      ‖T (TestFunction.ofSupportedIn hK gK)‖ ≤ C * (((r : ℝ) + 1) * X) / t := by
    rw [hEq t ht, mul_div_assoc]
    refine (hT (gt t)).trans (mul_le_mul_of_nonneg_left ?_ hC)
    exact supSeminorm_le_of_forall (div_nonneg (mul_nonneg (by positivity) hX0)
      (Nat.cast_nonneg _)) fun j hj x hx => hgt t ht x hx j hj
  have hlim : Tendsto (fun t : ℕ => C * (((r : ℝ) + 1) * X) / t) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  have h0 : ‖T (TestFunction.ofSupportedIn hK gK)‖ ≤ 0 :=
    ge_of_tendsto hlim (eventually_atTop.mpr ⟨1, hbound⟩)
  exact norm_le_zero_iff.mp h0

end Langlands.Stabilization.Geometric
