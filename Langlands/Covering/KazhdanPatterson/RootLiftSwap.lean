import Langlands.Covering.KazhdanPatterson.CorootDefectConjugation
import Langlands.Covering.KazhdanPatterson.KPRankOneBruhat

/-! # Exchanging opposite canonical root lifts -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL toGL_injective transvection)
open GeneralLinear (monomialRepresentative)
open GeneralLinear.Iwasawa (diagonalUnits)

variable {m : ℕ} {F W : Type*} [Field F] [Group W]
  {q : W →* SpecialLinearGroup (Fin (m + 1)) F} (e : ℕ) (hq : Function.Surjective q)
  (he : (e : F) ≠ 0) (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
  {i j : Fin (m + 1)} (hij : i ≠ j)

include hc hk he in
/-- The canonical lifts of one root group add their parameters. -/
theorem transvectionPowerLift_mul (a b : F) :
    transvectionPowerLift e hq hij a * transvectionPowerLift e hq hij b =
      transvectionPowerLift e hq hij (a + b) :=
  ((transvectionPowerHom e hq hc hk he hij).map_mul (Multiplicative.ofAdd a)
    (Multiplicative.ofAdd b)).symm

include hc hk he in
/-- Exchange of opposite root lifts. If `A = 1 + c v` is a unit, then
`x(v) y(c) = y(c / A) · d(A, c⁻¹)⁻¹ · h(A) · x(v / A)`, where `x` and `y` are the canonical
lifts of the root `(i, j)` and of its opposite, `h` is the canonical coroot lift and `d` its
defect. -/
theorem transvectionPowerLift_swap (v : F) (c A : Fˣ) (hA : (A : F) = 1 + c * v) :
    transvectionPowerLift e hq hij v * transvectionPowerLift e hq hij.symm c =
      transvectionPowerLift e hq hij.symm ((c : F) / A) *
        (((rootCorootPowerDefect e hq he hc hk hij A c⁻¹ : q.ker) : W)⁻¹ *
          rootCorootPowerLift e hq hij A) * transvectionPowerLift e hq hij (v / A) := by
  let x := transvectionPowerLift e hq hij
  let y := transvectionPowerLift e hq hij.symm
  let w := rootWeylPowerLift e hq i j hij
  let h := rootCorootPowerLift e hq hij
  let D : W := ((rootCorootPowerDefect e hq he hc hk hij A c⁻¹ : q.ker) : W)
  have hxadd (a b : F) : x a * x b = x (a + b) := transvectionPowerLift_mul e hq he hc hk hij a b
  have hyadd (a b : F) : y a * y b = y (a + b) :=
    transvectionPowerLift_mul e hq he hc hk hij.symm a b
  have hx0 : x 0 = 1 := transvectionPowerLift_zero e hq he hc hk hij
  have hy0 : y 0 = 1 := transvectionPowerLift_zero e hq he hc hk hij.symm
  have hw (s : Fˣ) : w s = x s * (y (-(↑s⁻¹ : F)) * x s) := rfl
  -- The opposite root lift is a Weyl lift between two root lifts.
  have h1 : y c = x (c : F)⁻¹ * w (-c⁻¹) * x (c : F)⁻¹ := by
    rw [hw]
    have hneg : (-(↑((-c⁻¹)⁻¹ : Fˣ) : F)) = c := by simp
    have hval : ((-c⁻¹ : Fˣ) : F) = -(c : F)⁻¹ := by simp
    rw [hneg, hval]
    calc
      y c = (x (c : F)⁻¹ * x (-(c : F)⁻¹)) * y c * (x (-(c : F)⁻¹) * x (c : F)⁻¹) := by
        rw [hxadd, hxadd, add_neg_cancel, neg_add_cancel, hx0, one_mul, mul_one]
      _ = _ := by group
  -- A root lift is a Weyl lift corrected by two root lifts.
  have h3 (s : Fˣ) : x s = y (↑s⁻¹) * x (-(s : F)) * w s := by
    rw [hw]
    calc
      x s = y (↑s⁻¹) * (x (-(s : F)) * x s) * y (-(↑s⁻¹ : F)) * x s := by
        rw [hxadd, neg_add_cancel, hx0, mul_one, hyadd, add_neg_cancel, hy0, one_mul]
      _ = _ := by group
  -- Two Weyl lifts multiply to the coroot lift up to the defect.
  have h4 : w (A * c⁻¹) * w (-c⁻¹) = D⁻¹ * h A := by
    show rootWeylPowerLift e hq i j hij (A * c⁻¹) * rootWeylPowerLift e hq i j hij (-c⁻¹) = _
    rw [rootWeylPowerLift_neg e hq he hc hk hij]
    change _ = (h A * h c⁻¹ * (h (A * c⁻¹))⁻¹)⁻¹ * h A
    simp only [h, rootCorootPowerLift]
    group
  have hD (g : W) : g * D⁻¹ = D⁻¹ * g :=
    (Subgroup.mem_center_iff.mp (hc (q.ker.inv_mem (rootCorootPowerDefect e hq he hc hk hij A
      c⁻¹).property)) g)
  have h5 (a : F) : x a * (D⁻¹ * h A) = (D⁻¹ * h A) * x ((A : F)⁻¹ * (A : F)⁻¹ * a) := by
    have hconj := rootCorootPowerLift_conj e hq he hc hk hij A ((A : F)⁻¹ * (A : F)⁻¹ * a)
    have hA0 : (A : F) ≠ 0 := A.ne_zero
    have hsc : (A : F) * A * ((A : F)⁻¹ * (A : F)⁻¹ * a) = a := by field_simp
    rw [hsc] at hconj
    change h A * x _ * (h A)⁻¹ = x a at hconj
    rw [← hconj, ← mul_assoc, hD]
    group
  have hc0 : (c : F) ≠ 0 := c.ne_zero
  have hA0 : (A : F) ≠ 0 := A.ne_zero
  have hs : v + (c : F)⁻¹ = ((A * c⁻¹ : Fˣ) : F) := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val, hA]
    field_simp
    ring
  have hsinv : ((↑(A * c⁻¹)⁻¹ : Fˣ) : F) = (c : F) / A := by
    simp [div_eq_mul_inv]
  have hlast : (A : F)⁻¹ * (A : F)⁻¹ * -((A * c⁻¹ : Fˣ) : F) + (c : F)⁻¹ = v / A := by
    rw [Units.val_mul, Units.val_inv_eq_inv_val]
    field_simp
    linear_combination hA
  calc
    x v * y c = (x v * x (c : F)⁻¹) * w (-c⁻¹) * x (c : F)⁻¹ := by rw [h1]; group
    _ = x ((A * c⁻¹ : Fˣ) : F) * w (-c⁻¹) * x (c : F)⁻¹ := by rw [hxadd, hs]
    _ = y (↑(A * c⁻¹)⁻¹) * (x (-((A * c⁻¹ : Fˣ) : F)) * (w (A * c⁻¹) * w (-c⁻¹))) *
          x (c : F)⁻¹ := by rw [h3 (A * c⁻¹)]; group
    _ = y (↑(A * c⁻¹)⁻¹) * ((D⁻¹ * h A) *
          x ((A : F)⁻¹ * (A : F)⁻¹ * -((A * c⁻¹ : Fˣ) : F))) * x (c : F)⁻¹ := by rw [h4, h5]
    _ = y (↑(A * c⁻¹)⁻¹) * (D⁻¹ * h A) *
          x ((A : F)⁻¹ * (A : F)⁻¹ * -((A * c⁻¹ : Fˣ) : F) + (c : F)⁻¹) := by
      rw [← hxadd]; group
    _ = _ := by rw [hsinv, hlast]

end Langlands.KazhdanPatterson
