import Langlands.Representation.RealReductive.SchmidCartanWallMatching

/-! # The transverse derivative condition for the Schmid numerator -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped BigOperators
open Classical

namespace Langlands.RealReductive

variable {W V : Type*} [Fintype W] [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The first transverse derivative of the chamber's exponential extension at the wall. -/
def schmidCartanNormalDerivative (rate : W → ℝ) (weight : W → V →ₗ[ℝ] ℂ)
    (coeff : W → ℂ) (x : V) : ℂ :=
  deriv (schmidSplitCartanExpansion rate (fun w y => weight w y) coeff x) 0

theorem schmidCartanNormalDerivative_eq_wallExpansion (rate : W → ℝ)
    (weight : W → V →ₗ[ℝ] ℂ) (coeff : W → ℂ) :
    schmidCartanNormalDerivative rate weight coeff =
      schmidCartanWallExpansion weight (fun w => (rate w : ℂ) * coeff w) := by
  funext x
  apply HasDerivAt.deriv
  unfold schmidSplitCartanExpansion schmidCartanWallExpansion
  apply HasDerivAt.fun_sum
  intro w _
  have h := ((((hasDerivAt_id (0 : ℝ)).const_mul (rate w)).ofReal_comp.const_add
    (weight w x)).cexp.const_mul (coeff w))
  simpa only [id_eq, mul_zero, Complex.ofReal_zero, add_zero, mul_one, mul_comm, mul_left_comm,
    mul_assoc] using h

/-- Matching first transverse derivatives determines the reflected
coefficient differences when only a reflection pair has the same wall weight. -/
theorem schmidCartanWall_coeff_sub_reflected_eq_of_deriv
    (rate : W → ℝ) (weight : W → V →ₗ[ℝ] ℂ) (c d : W → ℂ) (s : W → W)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hboundary : Set.EqOn (schmidCartanNormalDerivative rate weight c)
      (schmidCartanNormalDerivative rate weight d) U) (w : W) :
    c w - c (s w) = d w - d (s w) := by
  have hfix (j : W) : j ≠ s j := fun he =>
    hregular j (CharZero.eq_neg_self_iff.mp ((congrArg rate he).trans (hsrate j)))
  simp only [schmidCartanNormalDerivative_eq_wallExpansion] at hboundary
  have he := schmidCartanWallExpansion_pair_sum_eq_of_eqOn weight s hfix hpair
    (fun j => (rate j : ℂ) * c j) (fun j => (rate j : ℂ) * d j) hU hne hboundary w
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr (hregular w))
  simpa only [hsrate, Complex.ofReal_neg, neg_mul, ← sub_eq_add_neg, ← mul_sub] using he

/-- The odd transverse derivative equality on an open wall patch and polynomial
growth on the split ray determine the Schmid numerator. -/
theorem schmidSplitCartanExpansion_eq_numerator_of_normalDerivative
    {E : Type*} (weyl : Finset W) (positive : Finset E) (root : W → E) (sign : W → ℂ)
    (s : Equiv.Perm W) (hs : Function.Involutive s)
    (rate : W → ℝ) (weight : W → V →ₗ[ℝ] ℂ) (coeff : W → ℂ)
    (hsrate : ∀ w, rate (s w) = -rate w) (hregular : ∀ w, rate w ≠ 0)
    (hside : ∀ w ∈ weyl, root w ∈ positive ↔ rate w < 0)
    (hpair : ∀ j k, weight k = weight j ↔ k = j ∨ k = s j)
    {U : Set V} (hU : IsOpen U) (hne : U.Nonempty)
    (hboundary : Set.EqOn (schmidCartanNormalDerivative rate weight coeff)
      (schmidCartanNormalDerivative rate weight (fun w => if w ∈ weyl then sign w else 0)) U)
    (hgrowth : ∀ x : U, ∃ (C : ℝ) (n : ℕ), ∀ᶠ t : ℝ in atTop,
      ‖schmidSplitCartanExpansion rate (fun w (y : U) => weight w y) coeff x t‖ ≤ C * t ^ n)
    (x : U) (t : ℝ) :
    schmidSplitCartanExpansion rate (fun w (y : U) => weight w y) coeff x t =
      schmidSplitCartanNumerator weyl positive root sign
        (fun w => weight w x + (rate w * t : ℝ))
        (fun w => weight (s w) x + (rate (s w) * t : ℝ)) := by
  have hsep (a : ℝ) : LinearIndependent ℂ
      (fun w : {w : W // rate w = a} => fun y : U => Complex.exp (weight w y)) := by
    apply linearIndependent_exp_wall (fun w : {w : W // rate w = a} => weight w) _ hU hne
    intro j k he
    rcases (hpair j k).mp he.symm with hk | hk
    · exact Subtype.ext hk.symm
    · have hrate := (congrArg rate hk).trans (hsrate j)
      rw [k.property, j.property] at hrate
      exact (hregular j (j.property.trans (CharZero.eq_neg_self_iff.mp hrate))).elim
  exact schmidSplitCartanExpansion_eq_numerator weyl positive root sign s hs rate
    (fun w (y : U) => weight w y) coeff hsrate hregular hside hsep
    (schmidCartanWall_coeff_sub_reflected_eq_of_deriv rate weight coeff _ s hsrate hregular hpair
      hU hne hboundary) hgrowth x t

end Langlands.RealReductive
