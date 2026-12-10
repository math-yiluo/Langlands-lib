import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.Meromorphic.TruncatedMellinNumerator
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

/-! # Gamma regularization of Mellin families -/

noncomputable section

open Set Filter Complex

namespace Langlands.TruncatedMellin

/-- Iterating the reciprocal Gamma recurrence gives the Taylor denominator. -/
theorem inv_gamma_eq_denominator_mul (N : ℕ) (s : ℂ) :
    (Gamma s)⁻¹ = denominator N s * (Gamma (s + (N : ℂ)))⁻¹ := by
  induction N with
  | zero => simp [denominator]
  | succ N ih =>
    rw [ih, one_div_Gamma_eq_self_mul_one_div_Gamma_add_one]
    simp only [denominator, Fin.prod_univ_castSucc, Fin.val_castSucc, Fin.val_last,
      Nat.cast_succ, ← add_assoc, mul_assoc]

/-- Taylor numerators on expanding half-planes give an entire continuation after
multiplication of the original family by reciprocal Gamma. -/
def GammaRegularizedMellinStatement : Prop :=
  ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X]
    (L : X →L[ℂ] ℂ) (b : ℂ) (f : X → ℂ) (F : ℕ → X → ℂ),
    (∀ N, DifferentiableOn ℂ (F N) {x | -((N + 1 : ℕ) : ℝ) < (L x + b).re}) →
    (∀ N x, 0 < (L x + b).re → F N x = denominator (N + 1) (L x + b) * f x) →
    ∃ A : X → ℂ, Differentiable ℂ A ∧
      ∀ x, 0 < (L x + b).re → A x = (Gamma (L x + b))⁻¹ * f x

theorem gammaRegularizedMellin : GammaRegularizedMellinStatement := by
  classical
  intro X _ _ L b f F hF hf
  let u (x : X) := L x + b
  let C : Set X := {x | 0 < (u x).re}
  by_cases hC : C.Nonempty
  · let D (N : ℕ) : Set X := {x | -((N + 1 : ℕ) : ℝ) < (u x).re}
    let B (N : ℕ) (x : X) := (Gamma (u x + ((N + 1 : ℕ) : ℂ)))⁻¹ * F N x
    have hu : Differentiable ℂ u := L.differentiable.add_const b
    have hopen (N : ℕ) : IsOpen (D N) :=
      isOpen_lt continuous_const (continuous_re.comp hu.continuous)
    have hCopen : IsOpen C :=
      isOpen_lt continuous_const (continuous_re.comp hu.continuous)
    have hconv (N : ℕ) : Convex ℝ (D N) := by
      have h := (convex_halfSpace_re_gt (-((N + 1 : ℕ) : ℝ) - b.re)).linear_preimage
        (L.toLinearMap.restrictScalars ℝ)
      convert h using 1
      ext x
      change (-((N + 1 : ℕ) : ℝ) < (L x + b).re) ↔
        -((N + 1 : ℕ) : ℝ) - b.re < (L x).re
      rw [add_re, sub_lt_iff_lt_add]
    have hCD (N : ℕ) : C ⊆ D N := by
      intro x hx
      have hN : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.zero_lt_succ N
      exact (neg_lt_zero.mpr hN).trans hx
    have hmono {N M : ℕ} (hNM : N ≤ M) : D N ⊆ D M := by
      intro x hx
      have hcast : ((N + 1 : ℕ) : ℝ) ≤ ((M + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_le_succ hNM
      exact (neg_le_neg hcast).trans_lt hx
    have hBD (N : ℕ) : DifferentiableOn ℂ (B N) (D N) :=
      (differentiable_one_div_Gamma.comp (hu.add_const _)).differentiableOn.mul (hF N)
    have hBC (N : ℕ) : EqOn (B N) (fun x => (Gamma (u x))⁻¹ * f x) C := by
      intro x hx
      change (Gamma (u x + ((N + 1 : ℕ) : ℂ)))⁻¹ * F N x = (Gamma (u x))⁻¹ * f x
      rw [hf N x hx, inv_gamma_eq_denominator_mul (N + 1) (u x)]
      ring
    have hagree {N M : ℕ} (hNM : N ≤ M) : EqOn (B N) (B M) (D N) := by
      have hzero := Langlands.Analysis.Meromorphic.differentiableOn_eqOn_zero_of_isPreconnected
        ((hBD N).sub ((hBD M).mono (hmono hNM))) (hopen N) (hconv N).isPreconnected
        hCopen (hCD N) hC (fun x hx => sub_eq_zero.mpr ((hBC N hx).trans (hBC M hx).symm))
      exact fun x hx => sub_eq_zero.mp (hzero hx)
    have hcover (x : X) : ∃ N, x ∈ D N := by
      obtain ⟨N, hN⟩ := exists_nat_gt (-(u x).re)
      refine ⟨N, ?_⟩
      change -((N + 1 : ℕ) : ℝ) < (u x).re
      push_cast
      linarith
    choose n hn using hcover
    let A (x : X) := B (n x) x
    refine ⟨A, fun x => ?_, fun x hx => hBC (n x) hx⟩
    apply ((hBD (n x)).differentiableAt ((hopen (n x)).mem_nhds (hn x))).congr_of_eventuallyEq
    filter_upwards [(hopen (n x)).mem_nhds (hn x)] with y hy
    rcases le_total (n y) (n x) with h | h
    · exact hagree h (hn y)
    · exact (hagree h hy).symm
  · exact ⟨0, differentiable_const 0, fun x hx => (hC ⟨x, hx⟩).elim⟩

end Langlands.TruncatedMellin
