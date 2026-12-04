import Langlands.Covering.KazhdanPatterson.CorootConcatenation
import Langlands.Covering.KazhdanPatterson.SLAdjacentUnipotent

/-! # Rank-one moves for the canonical power lifts -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (toGL transvection transvection_add)
open GeneralLinear (monomialRepresentative)

variable {F W : Type*} [Field F] [Group W] {m : ℕ}
  {q : W →* SpecialLinearGroup (Fin m) F} (e : ℕ) (hq : Function.Surjective q)
  (he : (e : F) ≠ 0) (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

include he hc hk in
/-- The upper-unipotent lift of an upper transvection equals its canonical root lift. -/
theorem BruhatLiftData.unipotent_upperSLTransvection (L : BruhatLiftData q)
    {i j : Fin m} (hij : i < j) (t : F) :
    L.unipotent (upperSLTransvection hij t) = transvectionPowerLift e hq hij.ne t := by
  let x : Multiplicative F →* slUpperUnipotent m F :=
    { toFun := fun a => upperSLTransvection hij a.toAdd
      map_one' := Subtype.ext (by change transvection hij.ne 0 = 1; simp)
      map_mul' := fun a b => Subtype.ext (transvection_add hij.ne a.toAdd b.toAdd) }
  exact (transvectionPowerLift_eq_of_hom e hq hc hk he hij.ne (L.unipotent.comp x)
    (fun a => L.unipotent_projects (upperSLTransvection hij a)) t).symm

include he hc hk in
/-- A simple Weyl lift squares to the coroot lift evaluated at `-1`. -/
theorem rootWeylPowerLift_negOne_sq {i j : Fin m} (hij : i ≠ j) :
    rootWeylPowerLift e hq i j hij (-1 : Fˣ) * rootWeylPowerLift e hq i j hij (-1 : Fˣ) =
      rootCorootPowerLift e hq hij (-1 : Fˣ) := by
  rw [rootCorootPowerLift, rootWeylPowerLift_neg e hq he hc hk hij 1]

include he hc hk in
/-- The product of a nonzero root parameter and the lift at `-1` factors through
an opposite-root lift, a coroot lift, and a lift of the original root. -/
theorem transvectionPowerLift_mul_rootWeyl_negOne {i j : Fin m} (hij : i ≠ j) (a : Fˣ) :
    transvectionPowerLift e hq hij (a : F) * rootWeylPowerLift e hq i j hij (-1 : Fˣ) =
      transvectionPowerLift e hq hij.symm ((a⁻¹ : Fˣ) : F) * rootCorootPowerLift e hq hij a *
        transvectionPowerLift e hq hij (-((a⁻¹ : Fˣ) : F)) := by
  let X := transvectionPowerLift e hq hij
  let Y := transvectionPowerLift e hq hij.symm
  let w := rootWeylPowerLift e hq i j hij
  let s := w (-1)
  let t := rootCorootPowerLift e hq hij a
  let w₀ := Equiv.swap i j
  let d : Fin m → Fˣ := fun k => if k = i then 1 else if k = j then -1 else 1
  have hs : toGL (q s) = monomialRepresentative w₀ d := by
    change toGL (q (w (-1))) = _
    rw [show w = rootWeylPowerLift e hq i j hij from rfl, rootWeylPowerLift_projects e hq he,
      toGL_rootWeylMatrix]
    simp [w₀, d]
  have hsX (b : F) : s * X b * s⁻¹ = Y (-b) := by
    have h := conj_transvectionPowerLift e hq hc hk s hij (w₀.injective.ne hij)
      ((d i / d j : Fˣ) : F) (monomial_conj_transvection (q s) w₀ d hs hij) b
    simpa [w₀, d, X, Y, hij, hij.symm] using h
  have hsY (b : F) : s * Y b * s⁻¹ = X (-b) := by
    have h := conj_transvectionPowerLift e hq hc hk s hij.symm (w₀.injective.ne hij.symm)
      ((d j / d i : Fˣ) : F) (monomial_conj_transvection (q s) w₀ d hs hij.symm) b
    simpa [w₀, d, X, Y, hij, hij.symm] using h
  let c : Fin m → Fˣ := fun k => if k = i then a else if k = j then a⁻¹ else 1
  have ht : toGL (q t) = monomialRepresentative 1 c := by
    change toGL (q (rootCorootPowerLift e hq hij a)) = _
    rw [toGL_rootCorootPowerLift e hq he hc hk, monomialRepresentative, map_one, one_mul]
  have htY : t * Y (a : F) * t⁻¹ = Y ((a⁻¹ : Fˣ) : F) := by
    have h := conj_transvectionPowerLift e hq hc hk t hij.symm hij.symm
      ((c j / c i : Fˣ) : F) (monomial_conj_transvection (q t) 1 c ht hij.symm) (a : F)
    have heq : ((c j / c i : Fˣ) : F) * (a : F) = ((a⁻¹ : Fˣ) : F) := by
      rw [← Units.val_mul]
      simp [c, hij.symm, div_mul_cancel]
    simpa only [heq, Y] using h
  have hXneg (b : F) : X (-b) = (X b)⁻¹ :=
    (transvectionPowerHom e hq hc hk he hij).map_inv (Multiplicative.ofAdd b)
  have hws : w a * s = t := by
    change w a * w (-1) = w a * (w 1)⁻¹
    rw [show w = rootWeylPowerLift e hq i j hij from rfl, rootWeylPowerLift_neg e hq he hc hk hij 1]
  have hxw : X (a : F) * Y (-((a⁻¹ : Fˣ) : F)) = w a * X (-(a : F)) := by
    rw [hXneg]
    change _ = (X (a : F) * (Y (-((a⁻¹ : Fˣ) : F)) * X (a : F))) * (X (a : F))⁻¹
    group
  have hmove₁ := mul_inv_eq_iff_eq_mul.mp (hsX ((a⁻¹ : Fˣ) : F))
  have hmove₂ := (mul_inv_eq_iff_eq_mul.mp (hsY (a : F))).symm
  have hmove₃ := mul_inv_eq_iff_eq_mul.mp htY
  have hcalc : X (a : F) * s * X ((a⁻¹ : Fˣ) : F) = Y ((a⁻¹ : Fˣ) : F) * t := by
    calc
      _ = X (a : F) * (s * X ((a⁻¹ : Fˣ) : F)) := mul_assoc _ _ _
      _ = (X (a : F) * Y (-((a⁻¹ : Fˣ) : F))) * s := by rw [hmove₁, mul_assoc]
      _ = w a * (X (-(a : F)) * s) := by rw [hxw, mul_assoc]
      _ = (w a * s) * Y (a : F) := by rw [hmove₂, mul_assoc]
      _ = _ := by rw [hws, hmove₃]
  change X (a : F) * s = _
  calc
    _ = (X (a : F) * s * X ((a⁻¹ : Fˣ) : F)) * X (-((a⁻¹ : Fˣ) : F)) := by rw [hXneg, mul_inv_cancel_right]
    _ = _ := by rw [hcalc]

end Langlands.KazhdanPatterson
