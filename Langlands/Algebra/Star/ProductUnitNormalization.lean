import Mathlib.Algebra.Star.Basic
import Mathlib.Algebra.Group.Pi.Basic

/-!
# Congruence by units of a product with an involution
-/

namespace Langlands

variable {ι : Type*} [LinearOrder ι] {G : ι → Type*} [∀ i, Group (G i)]
  [StarMul ((i : ι) → G i)]

set_option quotPrecheck false in
local notation "U" => ((i : ι) → G i)

/-- For a product with an involution exchanging its coordinates by `c`, normalization
of a self-adjoint element reduces to normalization at the fixed coordinates. -/
theorem exists_productUnitNormalization
    (c : ι → ι) (hc : Function.Involutive c)
    (hcoord : ∀ i (x y : U), x (c i) = y (c i) → star x i = star y i)
    (s : U) (hs : star s = s)
    (hfixed : ∀ i, c i = i → ∃ w : U, (w * s * star w) i = 1) :
    ∃ g : U, g * s * star g = 1 := by
  classical
  let g : U := fun i =>
    if h : c i = i then (hfixed i h).choose i
    else if i < c i then (s i)⁻¹ else 1
  refine ⟨g, funext fun i => ?_⟩
  change g i * s i * star g i = 1
  by_cases h : c i = i
  · let w := (hfixed i h).choose
    have hg : g i = w i := dite_eq_left h
    have hstar : star g i = star w i := hcoord i g w (by rwa [h])
    rw [hg, hstar]
    exact (hfixed i h).choose_spec
  · have hne : i ≠ c i := fun h' => h h'.symm
    have hnot : c (c i) ≠ c i := fun h' => hne ((hc i).symm.trans h')
    rcases lt_or_gt_of_ne hne with hi | hi
    · have hlt : ¬ c i < c (c i) := by rw [hc i]; exact not_lt_of_gt hi
      have hnext : g (c i) = 1 := by
        simp only [g, dite_eq_right hnot, ite_eq_right hlt]
      have hstar : star g i = 1 := by
        simpa only [star_one, Pi.one_apply] using hcoord i g 1 hnext
      have hg : g i = (s i)⁻¹ := by simp only [g, dite_eq_right h, ite_eq_left hi]
      rw [hg, hstar, inv_mul_cancel, mul_one]
    · have hlt : c i < c (c i) := by rw [hc i]; exact hi
      have hnext : g (c i) = (s⁻¹) (c i) := by
        simp only [g, dite_eq_right hnot, ite_eq_left hlt, Pi.inv_apply]
      have hstar : star g i = (s i)⁻¹ := by
        simpa only [star_inv, hs, Pi.inv_apply] using hcoord i g s⁻¹ hnext
      have hg : g i = 1 := by simp only [g, dite_eq_right h, ite_eq_right (not_lt_of_gt hi)]
      rw [hg, hstar, one_mul, mul_inv_cancel]

/-- Choose a product unit normalizing a self-adjoint element under the involution. -/
noncomputable def productUnitNormalization
    (c : ι → ι) (hc : Function.Involutive c)
    (hcoord : ∀ i (x y : U), x (c i) = y (c i) → star x i = star y i)
    (s : U) (hs : star s = s)
    (hfixed : ∀ i, c i = i → ∃ w : U, (w * s * star w) i = 1) : U :=
  (exists_productUnitNormalization c hc hcoord s hs hfixed).choose

theorem productUnitNormalization_property
    (c : ι → ι) (hc : Function.Involutive c)
    (hcoord : ∀ i (x y : U), x (c i) = y (c i) → star x i = star y i)
    (s : U) (hs : star s = s)
    (hfixed : ∀ i, c i = i → ∃ w : U, (w * s * star w) i = 1) :
    let g := productUnitNormalization c hc hcoord s hs hfixed
    g * s * star g = 1 :=
  (exists_productUnitNormalization c hc hcoord s hs hfixed).choose_spec

end Langlands
