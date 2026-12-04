import Langlands.Global.GeneralLinearResidualIntervalScalars
import Mathlib.Analysis.Complex.Basic

/-! # The crossings in the first-coordinate contour shift -/

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

/-- Two aligned integer intervals whose centres differ by less than one
cannot have an oriented linked-interval pole. -/
theorem not_linked_of_close_aligned_centres (a b c d : ℤ)
    (h : ((a : ℝ) + b) / 2 - ((c : ℝ) + d) / 2 < 1) :
    ¬ (c < a ∧ a ≤ d + 1 ∧ d + 1 ≤ b) := by
  intro hlink
  have h₁ : c + 1 ≤ a := by omega
  have h₂ : (c : ℝ) + 1 ≤ a := by exact_mod_cast h₁
  have h₃ : (d : ℝ) + 1 ≤ b := by exact_mod_cast hlink.2.2
  linarith

/-- For a singleton the oriented excess of difference-one pairs occurs
precisely when it is one above the top of the other interval. -/
theorem singleton_linked_iff (a c d : ℤ) (hcd : c ≤ d) :
    (intervalDifferencePairs a a c d 0).card < (intervalDifferencePairs a a c d 1).card ↔
      a = d + 1 := by
  rw [card_intervalDifferencePairs_zero_lt_one_iff a a c d hcd]
  omega

/-- In the centre coordinates of a singleton and an interval, the pole
occurs at half their total length, measured from the other centre. -/
theorem singleton_crossing_centre_eq (a c d : ℤ) :
    a = d + 1 ↔ (a : ℝ) - ((c : ℝ) + d) / 2 = ((d : ℝ) - c + 2) / 2 := by
  constructor
  · intro h
    have h' : (a : ℝ) = (d : ℝ) + 1 := by exact_mod_cast h
    linarith
  · intro h
    have h' : (a : ℝ) = (d : ℝ) + 1 := by linarith
    exact_mod_cast h'

/-- The first coordinate meets the labelled interval at this complex
transverse parameter. -/
noncomputable def singletonCrossing (m : ℕ) (centre : ℂ) : ℂ :=
  centre + ((m : ℂ) + 1) / 2

/-- Nearby intervals with distinct real centres have distinct residue
locations. The shifts by half the total lengths lie on the half-integer
lattice. -/
theorem singletonCrossing_injOn_of_close_re {J : Type*} (m : J → ℕ) (z : J → ℂ)
    (S : Set J) (hsep : Set.InjOn (fun i => (z i).re) S)
    (hclose : ∀ i ∈ S, ∀ j ∈ S, |(z i).re - (z j).re| < 1 / 2) :
    Set.InjOn (fun i => singletonCrossing (m i) (z i)) S := by
  intro i hi j hj h
  have hRe := congrArg Complex.re h
  simp only [singletonCrossing, Complex.add_re, Complex.div_ofNat_re, Complex.natCast_re,
    Complex.one_re] at hRe
  have hdist := abs_lt.mp (hclose i hi j hj)
  have hlo : (-1 : ℝ) < (m j : ℝ) - m i := by linarith
  have hhi : (m j : ℝ) - m i < 1 := by linarith
  have hlo' : (-1 : ℤ) < (m j : ℤ) - m i := by exact_mod_cast hlo
  have hhi' : (m j : ℤ) - m i < 1 := by exact_mod_cast hhi
  have hm : m i = m j := by omega
  apply hsep hi hj
  rw [hm] at hRe
  exact add_right_cancel hRe

end Langlands.Global.GeneralLinearResidual
