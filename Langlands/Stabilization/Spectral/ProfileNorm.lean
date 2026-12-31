import Langlands.Analysis.TraceClassFiniteRankSeries
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

import Langlands.Analysis.TraceNormBoundsProof

/-! # A trace norm bound for uniform approximations of polynomial rank -/

noncomputable section
set_option autoImplicit false

open Filter
open scoped Topology
open Langlands.Analysis.OperatorIdeals

namespace Langlands.Stabilization.Spectral
namespace Profile

universe u

variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

omit [CompleteSpace E] in
private theorem finiteRank_sub (R S : E →L[ℂ] E)
    [FiniteDimensional ℂ R.toLinearMap.range] [FiniteDimensional ℂ S.toLinearMap.range] :
    FiniteDimensional ℂ (R - S).toLinearMap.range ∧
      Module.finrank ℂ (R - S).toLinearMap.range ≤
        Module.finrank ℂ R.toLinearMap.range + Module.finrank ℂ S.toLinearMap.range := by
  have h : (R - S).toLinearMap.range ≤ R.toLinearMap.range ⊔ S.toLinearMap.range := by
    change (R.toLinearMap - S.toLinearMap).range ≤ _
    simpa only [sub_eq_add_neg, LinearMap.range_neg] using
      LinearMap.range_add_le R.toLinearMap (-S.toLinearMap)
  exact ⟨Submodule.finiteDimensional_of_le h, (Submodule.finrank_mono h).trans
    (Submodule.finrank_add_le_finrank_add_finrank _ _)⟩

private theorem summable_div_succ_sq (c : ℝ) :
    Summable (fun n : ℕ => c / ((n : ℝ) + 1) ^ 2) := by
  have h := (Real.summable_nat_pow_inv (p := 2)).2 (by decide)
  simpa only [div_eq_mul_inv, Function.comp_apply, Nat.cast_succ] using
    (h.comp_injective Nat.succ_injective).mul_left c

private theorem norm_approx {I : Type u} (b : HilbertBasis I ℂ E) (A : E →L[ℂ] E)
    (R : ℕ → E →L[ℂ] E) (d : ℕ) (B C : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hR : ∀ n, FiniteDimensional ℂ (R n).toLinearMap.range)
    (hrank : ∀ n, (Module.finrank ℂ (R n).toLinearMap.range : ℝ) ≤ B * ((n : ℝ) + 1) ^ d)
    (herror : ∀ n, ‖A - R n‖ ≤ C / ((n : ℝ) + 1) ^ (d + 2)) :
    IsTraceClass A ∧ traceNormIn b A ≤ B * (‖A‖ + C) +
      (B * (2 ^ d + 1) * (2 * C)) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by
  let D : ℕ → E →L[ℂ] E
    | 0 => R 0
    | n + 1 => R (n + 1) - R n
  have hdiff (n : ℕ) :
      FiniteDimensional ℂ (D (n + 1)).toLinearMap.range ∧
        Module.finrank ℂ (D (n + 1)).toLinearMap.range ≤
          Module.finrank ℂ (R (n + 1)).toLinearMap.range +
            Module.finrank ℂ (R n).toLinearMap.range := by
    let := hR (n + 1)
    let := hR n
    exact finiteRank_sub (R (n + 1)) (R n)
  have hfinite (n : ℕ) : FiniteDimensional ℂ (D n).toLinearMap.range := by
    cases n with
    | zero => exact hR 0
    | succ n => exact (hdiff n).1
  have hDnorm (n : ℕ) : ‖D (n + 1)‖ ≤ (2 * C) / ((n : ℝ) + 1) ^ (d + 2) := by
    have hnext : C / (((n + 1 : ℕ) : ℝ) + 1) ^ (d + 2) ≤
        C / ((n : ℝ) + 1) ^ (d + 2) := by
      apply div_le_div_of_nonneg_left hC (by positivity)
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    have he : D (n + 1) = (A - R n) - (A - R (n + 1)) := by dsimp [D]; abel
    rw [he]
    calc
      ‖(A - R n) - (A - R (n + 1))‖ ≤ ‖A - R n‖ + ‖A - R (n + 1)‖ := norm_sub_le _ _
      _ ≤ C / ((n : ℝ) + 1) ^ (d + 2) + C / ((n : ℝ) + 1) ^ (d + 2) :=
        add_le_add (herror n) ((herror _).trans hnext)
      _ = _ := by ring
  have hquad (n : ℕ) : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (d + 2) :=
    pow_le_pow_right₀ (le_add_of_nonneg_left (Nat.cast_nonneg n)) (by omega)
  have hDn : Summable (fun n => ‖D n‖) := by
    apply (summable_nat_add_iff (f := fun n => ‖D n‖) 1).1
    exact (summable_div_succ_sq (2 * C)).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun n => (hDnorm n).trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (hquad n)))
  let B' : ℝ := B * (2 ^ d + 1)
  have hB' : 0 ≤ B' := mul_nonneg hB (by positivity)
  have hDrank (n : ℕ) :
      (Module.finrank ℂ (D (n + 1)).toLinearMap.range : ℝ) ≤ B' * ((n : ℝ) + 1) ^ d := by
    have hcast : (Module.finrank ℂ (D (n + 1)).toLinearMap.range : ℝ) ≤
        (Module.finrank ℂ (R (n + 1)).toLinearMap.range : ℝ) +
          (Module.finrank ℂ (R n).toLinearMap.range : ℝ) := by exact_mod_cast (hdiff n).2
    have hpow : (((n + 1 : ℕ) : ℝ) + 1) ^ d ≤ 2 ^ d * ((n : ℝ) + 1) ^ d := by
      rw [← mul_pow]
      apply pow_le_pow_left₀ (by positivity)
      push_cast
      linarith [Nat.cast_nonneg (α := ℝ) n]
    calc
      _ ≤ B * (((n + 1 : ℕ) : ℝ) + 1) ^ d + B * ((n : ℝ) + 1) ^ d :=
        hcast.trans (add_le_add (hrank (n + 1)) (hrank n))
      _ ≤ B * (2 ^ d * ((n : ℝ) + 1) ^ d) + B * ((n : ℝ) + 1) ^ d :=
        add_le_add (mul_le_mul_of_nonneg_left hpow hB) le_rfl
      _ = _ := by dsimp [B']; ring
  let m (n : ℕ) := (Module.finrank ℂ (D n).toLinearMap.range : ℝ) * ‖D n‖
  have hb (n : ℕ) : m (n+1) ≤ B' * (2 * C) / ((n : ℝ) + 1) ^ 2 := by
    calc
      _ ≤ (B' * ((n : ℝ) + 1) ^ d) * ((2 * C) / ((n : ℝ) + 1) ^ (d + 2)) :=
        mul_le_mul (hDrank n) (hDnorm n) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
  have hweighted : Summable m := (summable_nat_add_iff (f := m) 1).mp
    ((summable_div_succ_sq (B' * (2 * C))).of_nonneg_of_le (fun n => by unfold m; positivity) hb)
  have hlimit : Tendsto R atTop (𝓝 A) := by
    rw [← tendsto_sub_nhds_zero_iff, tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_)
      (summable_div_succ_sq C).tendsto_atTop_zero
    rw [norm_sub_rev]
    exact (herror n).trans (div_le_div_of_nonneg_left hC (by positivity) (hquad n))
  have hpartial (n : ℕ) : ∑ i ∈ Finset.range (n + 1), D i = R n := by
    induction n with
    | zero => simp [D]
    | succ n ih => rw [Finset.sum_range_succ, ih]; dsimp [D]; abel
  have he : HasSum D A := (hasSum_iff_tendsto_nat_of_summable_norm hDn).2
    ((tendsto_add_atTop_iff_nat 1).1 (by simpa only [hpartial] using hlimit))
  have h := (traceNormBounds.{u,u,0,0,0} E I b A).2 ℕ D hfinite hweighted he
  refine ⟨h.1, h.2.trans ?_⟩
  change ∑' n, m n ≤ _
  rw [hweighted.tsum_eq_zero_add]
  apply add_le_add
  · have h₀ : ‖R 0‖ ≤ ‖A‖ + C := by
      have h1 : ‖R 0 - A‖ ≤ C := by simpa [norm_sub_rev] using herror 0
      exact (norm_le_norm_add_norm_sub A (R 0)).trans
        (add_le_add le_rfl (by rw [norm_sub_rev]; exact h1))
    exact mul_le_mul (by simpa [D] using hrank 0) h₀ (norm_nonneg _) hB
  · have hs := ((summable_nat_add_iff (f := m) 1).mpr hweighted).tsum_le_tsum hb
      (summable_div_succ_sq (B' * (2 * C)))
    refine hs.trans_eq ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun n => by dsimp [B']; ring

/-- Suppress approximants whose error scale exceeds the norm bound. The
remaining error carries one factor of the square root of that bound. -/
theorem norm_decay {I : Type u} (b : HilbertBasis I ℂ E) (A : E →L[ℂ] E)
    (R : ℕ → E →L[ℂ] E) (d : ℕ) (B C w : ℝ) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hw : 0 ≤ w) (hw' : w ≤ 1) (hA : ‖A‖ ≤ C * w ^ 2)
    (hR : ∀ n, FiniteDimensional ℂ (R n).toLinearMap.range)
    (hrank : ∀ n, (Module.finrank ℂ (R n).toLinearMap.range : ℝ) ≤ B * ((n : ℝ) + 1) ^ d)
    (herror : ∀ n, ‖A - R n‖ ≤ C / ((n : ℝ) + 1) ^ (2 * (d + 2))) :
    IsTraceClass A ∧ traceNormIn b A ≤ (B * (2 * C) +
      (B * (2 ^ d + 1) * (2 * C)) * ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2) * w := by
  let r (n : ℕ) := (((n : ℝ) + 1) ^ (d + 2))⁻¹
  let Q (n : ℕ) := if w ≤ r n then (0 : E →L[ℂ] E) else R n
  have hQ (n : ℕ) : FiniteDimensional ℂ (Q n).toLinearMap.range := by
    unfold Q
    by_cases h : w ≤ r n
    · rw [ite_eq_left h]
      change FiniteDimensional ℂ (0 : E →ₗ[ℂ] E).range
      rw [LinearMap.range_zero]
      infer_instance
    · rw [ite_eq_right h]
      exact hR n
  have hr (n : ℕ) : (Module.finrank ℂ (Q n).toLinearMap.range : ℝ) ≤ B * ((n : ℝ) + 1) ^ d := by
    unfold Q
    by_cases h : w ≤ r n
    · rw [ite_eq_left h]
      change (Module.finrank ℂ (0 : E →ₗ[ℂ] E).range : ℝ) ≤ _
      rw [LinearMap.range_zero, finrank_bot, Nat.cast_zero]
      positivity
    · rw [ite_eq_right h]
      exact hrank n
  have he (n : ℕ) : ‖A - Q n‖ ≤ C * w / ((n : ℝ) + 1) ^ (d + 2) := by
    rw [div_eq_mul_inv, mul_assoc]
    change _ ≤ C * (w * r n)
    have hr0 : 0 ≤ r n := by unfold r; positivity
    unfold Q
    split
    · rename_i h
      rw [sub_zero]
      exact hA.trans (mul_le_mul_of_nonneg_left (by rw [sq]; gcongr) hC)
    · rename_i h
      refine (herror n).trans ?_
      rw [mul_comm 2, pow_mul, div_eq_mul_inv, ← inv_pow, sq]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_of_not_ge h) hr0) hC
  obtain ⟨ht, h⟩ := norm_approx b A Q d B (C * w) hB (by positivity) hQ hr he
  have hA' : ‖A‖ ≤ C * w := hA.trans (mul_le_mul_of_nonneg_left
    (by rw [sq]; exact mul_le_of_le_one_right hw hw') hC)
  refine ⟨ht, h.trans ?_⟩
  calc
    _ ≤ B * (C * w + C * w) + (B * (2 ^ d + 1) * (2 * (C * w))) *
        ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2 := by gcongr
    _ = _ := by ring

end Profile
end Langlands.Stabilization.Spectral
