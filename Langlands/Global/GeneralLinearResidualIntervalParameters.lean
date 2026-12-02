import Mathlib.Basic.Complex.BigOperators
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # The parameters of interval contributions to the residual spectrum of `GL_n`

In the notation of Mœglin–Waldspurger, §§II.2–II.3, the relative parameters `Z(p)` are
the imaginary translations of the centred segment exponents along each interval.
The rank-weighted sum of the translation coordinates is zero. For positive interval
lengths and block ranks, a nonempty family of intervals gives a single point exactly
when the family has one interval. -/

open scoped BigOperators

set_option autoImplicit false

noncomputable section

namespace Langlands.Global.GeneralLinearResidual

/-- The `j`-th exponent of the centred segment of length `m`, in decreasing order. -/
def intervalExponent (m : ℕ) (j : Fin m) : ℝ :=
  ((m : ℝ) + 1) / 2 - ((j : ℕ) + 1 : ℝ)

theorem sum_intervalExponent (m : ℕ) : ∑ j : Fin m, intervalExponent m j = 0 := by
  have hrev (j : Fin m) : intervalExponent m j.rev = -intervalExponent m j := by
    have h : (j.rev : ℕ) + (j : ℕ) + 1 = m := by rw [Fin.val_rev]; omega
    have hreal : (j.rev : ℝ) + (j : ℝ) + 1 = (m : ℝ) := by exact_mod_cast h
    unfold intervalExponent
    linarith
  have hsum : ∑ j : Fin m, intervalExponent m j.rev = ∑ j : Fin m, intervalExponent m j :=
    Equiv.sum_comp Fin.revPerm (intervalExponent m)
  simp_rw [hrev, Finset.sum_neg_distrib] at hsum
  linarith

variable {k : ℕ}

/-- The relative central-character equation for imaginary shifts of the interval centres.
`m i` is the length of interval `i`, and `d i` is the rank of each block in that interval. -/
def intervalCentreForm (m d : Fin k → ℕ) : (Fin k → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, (((m i * d i : ℕ) : ℝ) • LinearMap.proj i)

@[simp]
theorem intervalCentreForm_apply (m d : Fin k → ℕ) (z : Fin k → ℝ) :
    intervalCentreForm m d z = ∑ i, ((m i * d i : ℕ) : ℝ) * z i := by
  simp [intervalCentreForm, LinearMap.sum_apply]

/-- The real space parametrizing the imaginary translations of the interval centres. -/
abbrev IntervalCentreSpace (m d : Fin k → ℕ) :=
  LinearMap.ker (intervalCentreForm m d)

theorem finrank_intervalCentreSpace (m d : Fin k → ℕ) (hk : 0 < k)
    (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) :
    Module.finrank ℝ (IntervalCentreSpace m d) = k - 1 := by
  classical
  let i : Fin k := ⟨0, hk⟩
  let weight : ℝ := ((m i * d i : ℕ) : ℝ)
  have hweight : weight ≠ 0 := by
    change ((m i * d i : ℕ) : ℝ) ≠ 0
    exact_mod_cast (Nat.mul_pos (hm i) (hd i)).ne'
  have hsurj : Function.Surjective (intervalCentreForm m d) := by
    intro x
    refine ⟨Pi.single i (x / weight), ?_⟩
    rw [intervalCentreForm_apply, Finset.sum_eq_single i]
    · rw [Pi.single_eq_same]
      change weight * (x / weight) = x
      field_simp
    · intro j _ hji
      simp [Pi.single_eq_of_ne hji]
    · simp
  have h := LinearMap.finrank_range_add_finrank_ker (intervalCentreForm m d)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h
  change 1 + Module.finrank ℝ (IntervalCentreSpace m d) = k at h
  omega

/-- The slice `Re(s) = λ(p)` of the residual affine plane `V(p)` in determinant coordinates.
The central-character equation is the vanishing of the rank-weighted sum of all the
coordinates. Consecutive coordinates within an interval differ by one. -/
def IntervalParameterSlice (m d : Fin k → ℕ) :
    Set ((i : Fin k) → Fin (m i) → ℂ) :=
  {s | (∑ i, ∑ j, (d i : ℂ) * s i j) = 0 ∧
    (∀ i (j : Fin (m i)) (h : j.val + 1 < m i), s i j - s i ⟨j.val + 1, h⟩ = 1) ∧
    ∀ i j, (s i j).re = intervalExponent (m i) j}

private theorem intervalCentreSum_eq (m d : Fin k → ℕ)
    (s : (i : Fin k) → Fin (m i) → ℂ) (z : Fin k → ℝ)
    (hs : ∀ i j, (s i j).im = z i) :
    (∑ i, ∑ j, (d i : ℂ) * s i j).im = intervalCentreForm m d z := by
  simp only [Complex.im_sum, Complex.mul_im, Complex.natCast_re, Complex.natCast_im,
    zero_mul, add_zero, hs, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    intervalCentreForm_apply, Nat.cast_mul, mul_assoc]

private theorem intervalImaginary_eq_first {m d : Fin k → ℕ}
    (hp : ∀ i, 0 < m i) (s : IntervalParameterSlice m d) (i : Fin k)
    (j : Fin (m i)) : (s.val i j).im = (s.val i ⟨0, hp i⟩).im := by
  have h (a : ℕ) (ha : a < m i) : (s.val i ⟨a, ha⟩).im = (s.val i ⟨0, hp i⟩).im := by
    induction a with
    | zero => rfl
    | succ a ih =>
      have hprev : a < m i := by omega
      have hstep := congrArg Complex.im (s.property.2.1 i ⟨a, hprev⟩ ha)
      simp only [Complex.sub_im, Complex.one_im] at hstep
      exact (sub_eq_zero.mp hstep).symm.trans (ih hprev)
  exact h j.val j.isLt

/-- The imaginary translations of the interval centres give all parameters in the slice.
The inverse reads the imaginary part of the first coordinate in each interval. -/
def intervalParameterSliceEquiv (m d : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
    IntervalCentreSpace m d ≃ IntervalParameterSlice m d where
  toFun z := by
    let s (i : Fin k) (j : Fin (m i)) : ℂ := ⟨intervalExponent (m i) j, z.val i⟩
    refine ⟨s, ?_, ?_, fun _ _ => rfl⟩
    · apply Complex.ext
      · simp only [Complex.re_sum, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
          zero_mul, sub_zero, s, ← Finset.mul_sum, sum_intervalExponent, mul_zero,
          Finset.sum_const_zero, Complex.zero_re]
      · rw [intervalCentreSum_eq m d s z.val (fun _ _ => rfl)]
        exact z.property
    · intro i j h
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.one_re, s, intervalExponent, Nat.cast_add, Nat.cast_one]
        ring
      · simp [s]
  invFun s := by
    let z (i : Fin k) := (s.val i ⟨0, hm i⟩).im
    refine ⟨z, ?_⟩
    rw [LinearMap.mem_ker, ← intervalCentreSum_eq m d s.val z
      (intervalImaginary_eq_first hm s)]
    rw [s.property.1, Complex.zero_im]
  left_inv z := Subtype.ext rfl
  right_inv s := by
    apply Subtype.ext
    funext i j
    exact Complex.ext (s.property.2.2 i j).symm (intervalImaginary_eq_first hm s i j).symm

/-- A contribution without a free parameter has a single interval. -/
theorem subsingleton_intervalParameterSlice_iff (m d : Fin k → ℕ)
    (hk : 0 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i) :
    Subsingleton (IntervalParameterSlice m d) ↔ k = 1 := by
  rw [← (intervalParameterSliceEquiv m d hm).subsingleton_congr,
    ← Module.finrank_eq_zero_iff_of_free ℝ (IntervalCentreSpace m d),
    finrank_intervalCentreSpace m d hk hm hd]
  omega

/-- On a one-point slice the parameters are the centred segment exponents. -/
theorem eq_intervalExponent_of_subsingleton {m d : Fin k → ℕ}
    (hm : ∀ i, 0 < m i) (h : Subsingleton (IntervalParameterSlice m d))
    (s : IntervalParameterSlice m d) (i : Fin k) (j : Fin (m i)) :
    s.val i j = (intervalExponent (m i) j : ℂ) :=
  congrArg (fun t : IntervalParameterSlice m d => t.val i j)
    (h.elim s (intervalParameterSliceEquiv m d hm 0))

end Langlands.Global.GeneralLinearResidual
