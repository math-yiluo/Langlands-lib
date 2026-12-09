import Langlands.Covering.KazhdanPatterson.KPSimpleResidueLifts
import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedCoroot

/-! # The canonical coroot in the simple residue lift -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear (monomialRepresentative)
open Matrix.SpecialLinearGroup (toGL)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)

attribute [local instance] trivialCoefficientAction

universe u

section Local

variable {F A : Type u} [Field F] [CommGroup A] {r n : ℕ}
  (τ : CentralTwoCocycle (GeneralLinear r F) A)

private theorem transvectionUnit_eq_generalLinear {i j : Fin r} (hij : i ≠ j) (t : F) :
    transvectionUnit hij t = GeneralLinear.transvectionUnit i j hij t :=
  Units.ext rfl

private theorem localPowerRootLift_inv (hA : ∀ a : A, a ^ n = 1)
    {i j : Fin r} (hij : i ≠ j) (t : F) :
    (kpLocalPowerRootLift τ n hij t)⁻¹ = kpLocalPowerRootLift τ n hij (-t) := by
  rw [kpLocalPowerRootLift, kpLocalPowerRootLift, ← inv_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection τ) τ.ker_projection_le_center
  · exact fun z hz => τ.ker_projection_pow n hA z (MonoidHom.mem_ker.mp hz)
  · simp only [map_inv, projection_sectionMap, transvectionUnit_eq_generalLinear,
      inv_transvectionUnit, mul_neg]

private theorem localPowerRootLift_conj (hA : ∀ a : A, a ^ n = 1)
    {g : τ.Extension} {w : Equiv.Perm (Fin r)} {d : Fin r → Fˣ}
    (hg : projection τ g = monomialRepresentative w d)
    {i j : Fin r} (hij : i ≠ j) (t : F) :
    g * kpLocalPowerRootLift τ n hij t * g⁻¹ =
      kpLocalPowerRootLift τ n (w.injective.ne hij) ((↑(d i / d j) : F) * t) := by
  rw [kpLocalPowerRootLift, kpLocalPowerRootLift, ← conj_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection τ) τ.ker_projection_le_center
  · exact fun z hz => τ.ker_projection_pow n hA z (MonoidHom.mem_ker.mp hz)
  · simp only [map_mul, map_inv, projection_sectionMap, hg, transvectionUnit_eq_generalLinear]
    rw [monomialRepresentative_conj_transvectionUnit, mul_left_comm ((↑(d i / d j) : F))]

private theorem projection_localWeylRootLift (hn : (n : F) ≠ 0)
    {i j : Fin r} (hij : i ≠ j) (a : Fˣ) :
    projection τ (kpLocalWeylRootLift τ n hij a) =
      monomialRepresentative (Equiv.swap i j)
        (fun k => if k = i then -a⁻¹ else if k = j then a else 1) := by
  have hroot {k l : Fin r} (hkl : k ≠ l) (t : F) :
      projection τ (kpLocalPowerRootLift τ n hkl t) =
        toGL (Matrix.SpecialLinearGroup.transvection hkl t) := by
    rw [kpLocalPowerRootLift, map_pow, projection_sectionMap, transvectionUnit_eq_generalLinear,
      transvectionUnit_pow, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
    exact Units.ext rfl
  rw [← toGL_rootWeylMatrix i j hij a]
  simp only [kpLocalWeylRootLift, rootWeylMatrix, map_mul, hroot]

/-- Dividing the signed Gauss word by its value at one on the left gives the
canonical coroot at the inverse parameter. -/
def KPLocalWeylRootLiftInvMulStatement : Prop :=
  (∀ a : A, a ^ n = 1) → (n : F) ≠ 0 →
  ∀ {i j : Fin r} (hij : i ≠ j) (a : Fˣ),
    (kpLocalWeylRootLift τ n hij 1)⁻¹ * kpLocalWeylRootLift τ n hij a =
      kpLocalCorootLift τ n hij a⁻¹

theorem kpLocalWeylRootLift_inv_mul : KPLocalWeylRootLiftInvMulStatement (n := n) τ := by
  intro hA hn i j hij a
  let W := kpLocalWeylRootLift τ n hij
  let X := kpLocalPowerRootLift τ n hij
  let Y := kpLocalPowerRootLift τ n hij.symm
  let t : F := ↑(a⁻¹)
  let u : F := -(a : F)
  have hw : W (-1) = (W 1)⁻¹ := by
    simp only [W, kpLocalWeylRootLift, mul_inv_rev, localPowerRootLift_inv τ hA,
      Units.val_one, Units.val_neg, inv_one, inv_neg, neg_neg, mul_assoc]
  have hconj : W a⁻¹ * X t * (W a⁻¹)⁻¹ = Y u := by
    let d (k : Fin r) : Fˣ := if k = i then -(a⁻¹)⁻¹ else if k = j then a⁻¹ else 1
    have hd : (↑(d i / d j) : F) * t = u := by
      simp only [d, t, u, ite_true, ite_eq_right hij.symm, inv_inv,
        Units.val_div_eq_div_val, Units.val_neg]
      exact div_mul_cancel₀ _ (a⁻¹).ne_zero
    have h := localPowerRootLift_conj τ hA (projection_localWeylRootLift τ hn hij a⁻¹) hij t
    simpa only [X, Y, W, ← hd, d, Equiv.swap_apply_left, Equiv.swap_apply_right] using h
  have hword : X t * (Y u * X t) = Y u * (X t * Y u) := by
    have h := eq_mul_of_mul_inv_eq hconj
    change (X t * (Y u * X t)) * X t = Y u * (X t * (Y u * X t)) at h
    apply mul_right_cancel (b := X t)
    simpa only [mul_assoc] using h
  have h₁ : W (-1) * X (a : F) * (W (-1))⁻¹ = Y u := by
    have h := localPowerRootLift_conj τ hA (projection_localWeylRootLift τ hn hij (-1)) hij
      (a : F)
    simpa [W, X, Y, u, hij.symm] using h
  have h₂ : W (-1) * Y (-t) * (W (-1))⁻¹ = X t := by
    have h := localPowerRootLift_conj τ hA (projection_localWeylRootLift τ hn hij (-1))
      hij.symm (-t)
    simpa [W, X, Y, hij.symm] using h
  change (W 1)⁻¹ * (X (a : F) * (Y (-t) * X (a : F))) = W a⁻¹ * W (-1)
  rw [← hw]
  calc
    _ = ((W (-1) * X (a : F) * (W (-1))⁻¹) *
        ((W (-1) * Y (-t) * (W (-1))⁻¹) * (W (-1) * X (a : F) * (W (-1))⁻¹))) *
        W (-1) := by group
    _ = _ := by
      rw [h₁, h₂, ← hword]
      rfl

end Local

/-- The residue lift differs from the canonical coroot at the inverse parameter
by the residue lift at one. -/
theorem kpSimpleResidueChangeLift_eq_mul_coroot {F : Type u} [Field F] {s n : ℕ}
    (τ : CentralTwoCocycle (GeneralLinear (s + 1) F) (rootsOfUnity n F))
    (hn : (n : F) ≠ 0) (g : τ.Extension) (i : Fin s) (a : Fˣ) :
    kpSimpleResidueChangeLift τ g i a = kpSimpleResidueChangeLift τ g i 1 *
      kpLocalCorootLift τ n (Fin.castSucc_lt_succ (i := i)).ne a⁻¹ := by
  let hij := (Fin.castSucc_lt_succ (i := i)).ne
  have hA (z : rootsOfUnity n F) : z ^ n = 1 := Subtype.ext z.property
  have h (b : Fˣ) :
      kpSimpleResidueChangeLift τ g i b = g⁻¹ * kpLocalWeylRootLift τ n hij b := by
    simp only [kpSimpleResidueChangeLift, kpLocalWeylRootLift, kpLocalPowerRootLift,
      kpTransvectionPowerLift, transvectionUnit_eq_generalLinear, Units.val_inv_eq_inv_val,
      mul_assoc]
  rw [h, h, ← kpLocalWeylRootLift_inv_mul τ hA hn hij a]
  group

end Langlands.KazhdanPatterson
