import Langlands.Analysis.TraceClassFiniteRankSeries
import Mathlib.Analysis.PSeries
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! # Trace class from polynomial rank bounds and norm approximation -/

noncomputable section

set_option autoImplicit false

open Filter
open scoped Topology

namespace Langlands.Analysis.OperatorIdeals

universe u

/-- Polynomial rank growth and norm error of reciprocal order two higher imply
that the approximated operator is trace class. -/
def TraceClassFiniteRankApproximationStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) (R : ℕ → E →L[ℂ] E) (d : ℕ) (B C : ℝ),
    0 ≤ B → 0 ≤ C →
    (∀ n, FiniteDimensional ℂ (R n).toLinearMap.range) →
    (∀ n, (Module.finrank ℂ (R n).toLinearMap.range : ℝ) ≤ B * ((n : ℝ) + 1) ^ d) →
    (∀ n, ‖A - R n‖ ≤ C / ((n : ℝ) + 1) ^ (d + 2)) →
    IsTraceClass A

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

/-- The finite-rank approximation criterion for trace class. -/
theorem traceClassFiniteRankApproximation :
    TraceClassFiniteRankApproximationStatement.{u} := by
  intro E _ _ _ A R d B C hB hC hR hrank herror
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
  have hweighted : Summable (fun n => (Module.finrank ℂ (D n).toLinearMap.range : ℝ) * ‖D n‖) := by
    apply (summable_nat_add_iff (f := fun n => (Module.finrank ℂ (D n).toLinearMap.range : ℝ) *
      ‖D n‖) 1).1
    refine (summable_div_succ_sq (B' * (2 * C))).of_nonneg_of_le (fun _ => by positivity) fun n => ?_
    calc
      _ ≤ (B' * ((n : ℝ) + 1) ^ d) * ((2 * C) / ((n : ℝ) + 1) ^ (d + 2)) :=
        mul_le_mul (hDrank n) (hDnorm n) (norm_nonneg _) (by positivity)
      _ = _ := by rw [pow_add]; field_simp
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
  apply traceClassFiniteRankSeries E ℕ D A hfinite hweighted
  apply (hasSum_iff_tendsto_nat_of_summable_norm hDn).2
  exact (tendsto_add_atTop_iff_nat 1).1 (by simpa only [hpartial] using hlimit)

end Langlands.Analysis.OperatorIdeals
