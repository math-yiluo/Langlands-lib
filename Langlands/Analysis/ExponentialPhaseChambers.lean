import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Algebra.Order.Floor.Ring

/-! # Finite convex chambers for bounded phase differences -/

open Set

set_option autoImplicit false

namespace Langlands.Analysis

private theorem exp_angle_eq_one_iff (a : ℝ) :
    Complex.exp ((a : ℂ) * Complex.I) = 1 ↔ ∃ k : ℤ, a = (k : ℝ) * (2 * Real.pi) := by
  rw [Complex.exp_eq_one_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    simpa [Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
  · rintro ⟨k, rfl⟩
    exact ⟨k, by push_cast; ring⟩

/-- In the range of phase differences of absolute value less than `4π`, avoiding
the multiples of `2π` defines a union of finitely many open convex chambers. -/
def ExponentialPhaseChambersStatement : Prop :=
  ∀ {V W : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] [Fintype W]
    (L : W → V →L[ℝ] ℝ),
    ∃ U : (W → ↥(Finset.Icc (-2 : ℤ) 1)) → Set V,
      (∀ k, IsOpen (U k) ∧ Convex ℝ (U k)) ∧ ∀ x : V,
        (∀ w, |L w x| < 2 * (2 * Real.pi) ∧ Complex.exp ((L w x : ℂ) * Complex.I) ≠ 1) ↔
          ∃ k, x ∈ U k

theorem exponentialPhaseChambers : ExponentialPhaseChambersStatement := by
  classical
  intro V W _ _ _ _ L
  let q := 2 * Real.pi
  have hq : 0 < q := by dsimp [q]; positivity
  let A (w : W) : V →L[ℝ] ℝ := q⁻¹ • L w
  have hA (w : W) (x : V) : A w x = L w x / q := by
    simp [A, div_eq_mul_inv, mul_comm]
  have hphase (w : W) (x : V) :
      (|L w x| < 2 * q ∧ Complex.exp ((L w x : ℂ) * Complex.I) ≠ 1) ↔
        |A w x| < 2 ∧ ¬ ∃ k : ℤ, A w x = (k : ℝ) := by
    simp only [hA, abs_div, abs_of_pos hq, div_lt_iff₀ hq, ne_eq, exp_angle_eq_one_iff,
      div_eq_iff hq.ne', q]
  let U (k : W → ↥(Finset.Icc (-2 : ℤ) 1)) :=
    ⋂ w, A w ⁻¹' Ioo ((k w).val : ℝ) (((k w).val : ℝ) + 1)
  refine ⟨U, ?_, ?_⟩
  · intro k
    exact ⟨isOpen_iInter_of_finite fun w => isOpen_Ioo.preimage (A w).continuous,
      convex_iInter fun w => (convex_Ioo _ _).linear_preimage (A w).toLinearMap⟩
  intro x
  constructor
  · intro hx
    have hbound (w : W) := (hphase w x).mp (hx w)
    let k (w : W) : ℤ := ⌊A w x⌋
    have hk (w : W) : k w ∈ Finset.Icc (-2 : ℤ) 1 := by
      obtain ⟨hlo, hhi⟩ := abs_lt.mp (hbound w).1
      refine Finset.mem_Icc.mpr ⟨Int.le_floor.mpr ?_, ?_⟩
      · simpa only [Int.cast_neg, Int.cast_ofNat] using hlo.le
      · have : k w < 2 := Int.floor_lt.mpr (by simpa only [Int.cast_ofNat] using hhi)
        omega
    refine ⟨fun w => ⟨k w, hk w⟩, mem_iInter.mpr fun w => ?_⟩
    refine ⟨lt_of_le_of_ne (Int.floor_le _) ?_, Int.lt_floor_add_one _⟩
    exact fun he => (hbound w).2 ⟨k w, he.symm⟩
  · rintro ⟨k, hx⟩ w
    have hw : A w x ∈ Ioo ((k w).val : ℝ) (((k w).val : ℝ) + 1) := mem_iInter.mp hx w
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_Icc.mp (k w).property
    have hlo : -(2 : ℝ) ≤ ((k w).val : ℝ) := by exact_mod_cast hk₁
    have hhi : ((k w).val : ℝ) ≤ 1 := by exact_mod_cast hk₂
    apply (hphase w x).mpr
    refine ⟨abs_lt.mpr ⟨hlo.trans_lt hw.1, hw.2.trans_le (by linarith)⟩, ?_⟩
    rintro ⟨j, hj⟩
    rw [hj] at hw
    have h₁ : (k w).val < j := by exact_mod_cast hw.1
    have h₂ : j < (k w).val + 1 := by exact_mod_cast hw.2
    omega

end Langlands.Analysis
