import Langlands.Global.Factors.CuspidalPairPoleContinuation
import Mathlib.Analysis.Analytic.Constructions

/-! # The regularized scalar for reversing a residual interval

Mœglin–Waldspurger §II.2 multiplies the scalar for reversing each interval
by the linear equations of its adjacent shifts. The resulting product is
holomorphic near the interval plane and has a constant nonzero value there.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

open CuspidalPairPoles (HasSimplePoleProfile regularizeSimplePoles regularizeSimplePoles_spec)
open Finset Set

/-- The positive roots inverted when an interval of `m` positions is reversed. -/
def reversalInversions (m : ℕ) : Finset (Fin m × Fin m) :=
  univ.filter (fun ij => ij.1 < ij.2)

/-- The reversal factor for one pair after multiplying the numerator by the
adjacent-root equation when the positions are consecutive. The expression
`regularizeSimplePoles Λ z / z` extends `(z - 1) * Λ z` near `z = 1`. -/
def regularizedReversalFactor (Λ E : ℂ → ℂ) (adjacent : Bool) (z : ℂ) : ℂ :=
  (if adjacent then regularizeSimplePoles Λ z / z else Λ z) / (Λ (z + 1) * E z)

/-- The regularized scalar for the reversing permutation of an interval.
`Λ` is the completed self-pair function and `E` is its epsilon factor. -/
def regularizedReversalScalar {m : ℕ} (Λ E : ℂ → ℂ) (s : Fin m → ℂ) : ℂ :=
  ∏ ij ∈ reversalInversions m,
    regularizedReversalFactor Λ E (decide (ij.1.val + 1 = ij.2.val)) (s ij.1 - s ij.2)

/-- Away from the two exceptional numerator arguments, this expression equals
the product of adjacent-root equations times the original reversal scalar. -/
theorem regularizedReversalScalar_eq_rootProduct_mul {m : ℕ} {Λ : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (E : ℂ → ℂ) (s : Fin m → ℂ)
    (haway : ∀ i j : Fin m, i < j → s i - s j ∉ ({0, 1} : Set ℂ)) :
    regularizedReversalScalar Λ E s =
      (∏ ij ∈ (reversalInversions m).filter (fun ij => ij.1.val + 1 = ij.2.val),
        (s ij.1 - s ij.2 - 1)) *
      ∏ ij ∈ reversalInversions m, Λ (s ij.1 - s ij.2) /
        (Λ (s ij.1 - s ij.2 + 1) * E (s ij.1 - s ij.2)) := by
  have hreg := regularizeSimplePoles_spec hΛ.1 (fun z hz => ⟨(hΛ.2 z hz).1, (hΛ.2 z hz).2.1⟩)
  unfold regularizedReversalScalar
  rw [prod_filter, ← prod_mul_distrib]
  apply prod_congr rfl
  intro ij hij
  have hij' : ij.1 < ij.2 := (mem_filter.mp hij).2
  let z := s ij.1 - s ij.2
  have hz := haway ij.1 ij.2 hij'
  have hz₀ : z ≠ 0 := fun h => hz (by simp [← h, z])
  change regularizedReversalFactor Λ E (decide (ij.1.val + 1 = ij.2.val)) z = _
  by_cases hadj : ij.1.val + 1 = ij.2.val
  · simp only [hadj, decide_true, ite_true]
    change (regularizeSimplePoles Λ z / z) / (Λ (z + 1) * E z) =
      (z - 1) * (Λ z / (Λ (z + 1) * E z))
    rw [hreg.2.1 z hz, mul_assoc, mul_div_cancel_left₀ _ hz₀, mul_div_assoc]
  · simp [regularizedReversalFactor, hadj, z]

private theorem sub_eq_index_sub_of_consecutive {m : ℕ} (s : Fin m → ℂ)
    (h : ∀ i j : Fin m, i.val + 1 = j.val → s i - s j = 1) (i j : Fin m) :
    s i - s j = (j.val : ℂ) - i.val := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    have hcoord (k : Fin (m + 1)) : s k = s 0 - (k.val : ℂ) := by
      refine Fin.induction (by simp) (fun k hk => ?_) k
      have hg := h k.castSucc k.succ rfl
      simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one] at hk ⊢
      linear_combination hk - hg
    rw [hcoord i, hcoord j]
    ring

private theorem regularizedReversalFactor_analyticAt_and_ne_zero {Λ E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hR : ∀ z : ℂ, 1 < z.re → AnalyticAt ℂ Λ z ∧ Λ z ≠ 0)
    (hE : ∀ z : ℂ, AnalyticAt ℂ E z ∧ E z ≠ 0)
    {z : ℂ} {adjacent : Bool} (hz : 1 ≤ z.re)
    (hadj : adjacent = true → z = 1) (hfar : adjacent = false → 1 < z.re) :
    AnalyticAt ℂ (regularizedReversalFactor Λ E adjacent) z ∧
      regularizedReversalFactor Λ E adjacent z ≠ 0 := by
  have hz' : 1 < (z + 1).re := by simp only [Complex.add_re, Complex.one_re]; linarith
  obtain ⟨hΛa, hΛ₀⟩ := hR _ hz'
  have hΛa' : AnalyticAt ℂ (fun w => Λ (w + 1)) z :=
    hΛa.comp (f := fun w : ℂ => w + 1) (x := z) (by fun_prop)
  have ha := hΛa'.fun_mul (hE z).1
  have h₀ := mul_ne_zero hΛ₀ (hE z).2
  cases adjacent with
  | false =>
    obtain ⟨hLa, hL₀⟩ := hR z (hfar rfl)
    exact ⟨hLa.fun_div ha h₀, div_ne_zero hL₀ h₀⟩
  | true =>
    have hreg := regularizeSimplePoles_spec hΛ.1
      (fun w hw => ⟨(hΛ.2 w hw).1, (hΛ.2 w hw).2.1⟩)
    have hz₀ : z ≠ 0 := by rw [hadj rfl]; exact one_ne_zero
    have hzmem : z ∈ ({0, 1} : Set ℂ) := by simp [hadj rfl]
    have hreg₀ := (hreg.2.2 z hzmem).mpr ((hΛ.2 z hzmem).2.2.mpr hpole)
    have hrega := (hreg.1 z (mem_univ z)).fun_div analyticAt_id hz₀
    exact ⟨hrega.fun_div ha h₀, div_ne_zero (div_ne_zero hreg₀ hz₀) h₀⟩

/-- At each point of the interval plane the regularized reversal factor is
holomorphic and has the same nonzero value, given by evaluation on `s i = -i`. -/
theorem regularizedReversalScalar_on_interval {m : ℕ} {Λ E : ℂ → ℂ} {cond : Prop}
    (hΛ : HasSimplePoleProfile Λ cond) (hpole : cond)
    (hR : ∀ z : ℂ, 1 < z.re → AnalyticAt ℂ Λ z ∧ Λ z ≠ 0)
    (hE : ∀ z : ℂ, AnalyticAt ℂ E z ∧ E z ≠ 0)
    (s : Fin m → ℂ) (hs : ∀ i j : Fin m, i.val + 1 = j.val → s i - s j = 1) :
    AnalyticAt ℂ (regularizedReversalScalar Λ E) s ∧
      regularizedReversalScalar Λ E s ≠ 0 ∧
      regularizedReversalScalar Λ E s = regularizedReversalScalar Λ E (fun i : Fin m => -(i.val : ℂ)) := by
  have hd := sub_eq_index_sub_of_consecutive s hs
  have hterms (ij : Fin m × Fin m) (hij : ij ∈ reversalInversions m) :
      AnalyticAt ℂ (regularizedReversalFactor Λ E (decide (ij.1.val + 1 = ij.2.val)))
        (s ij.1 - s ij.2) ∧
      regularizedReversalFactor Λ E (decide (ij.1.val + 1 = ij.2.val)) (s ij.1 - s ij.2) ≠ 0 := by
    have hij' : ij.1.val < ij.2.val := (mem_filter.mp hij).2
    apply regularizedReversalFactor_analyticAt_and_ne_zero hΛ hpole hR hE
    · rw [hd, Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
      have hi : ((ij.1.val + 1 : ℕ) : ℝ) ≤ ij.2.val := by exact_mod_cast (show _ ≤ _ by omega)
      push_cast at hi
      linarith
    · intro h
      have h' := of_decide_eq_true h
      rw [hd, ← h']
      push_cast
      ring
    · intro h
      have hn : ij.1.val + 1 ≠ ij.2.val := of_decide_eq_false h
      have hlt : ((ij.1.val + 1 : ℕ) : ℝ) < ij.2.val := by exact_mod_cast (show _ < _ by omega)
      rw [hd, Complex.sub_re, Complex.natCast_re, Complex.natCast_re]
      push_cast at hlt
      linarith
  unfold regularizedReversalScalar
  refine ⟨Finset.analyticAt_fun_prod _ (fun ij hij => ?_), Finset.prod_ne_zero_iff.mpr
    (fun ij hij => (hterms ij hij).2), Finset.prod_congr rfl (fun ij _ => ?_)⟩
  · have hproj (i : Fin m) : AnalyticAt ℂ (fun w : Fin m → ℂ => w i) s :=
      (ContinuousLinearMap.proj (R := ℂ) i).analyticAt s
    exact (hterms ij hij).1.comp (f := fun w : Fin m → ℂ => w ij.1 - w ij.2)
      (x := s) ((hproj ij.1).fun_sub (hproj ij.2))
  · rw [hd]
    congr 1
    ring

end Langlands.Global.GeneralLinearResidual
