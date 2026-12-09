import Langlands.Covering.KazhdanPatterson.KPLevelNormalizedBruhat
import Langlands.Covering.KazhdanPatterson.KPSimpleResidueCoroot

/-! # The signed simple Bruhat identity in the cover -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open Langlands.Geometry.Building.GeneralLinearParahoric (transvectionUnit)
open NormalizedTwoCocycle.Extension (projection projection_sectionMap sectionMap)

attribute [local instance] trivialCoefficientAction

universe u

variable {F A : Type u} [Field F] [CommGroup A] {r n : ℕ}
  (τ : CentralTwoCocycle (GeneralLinear r F) A)
  (hA : ∀ a : A, a ^ n = 1)

include hA in
private theorem inv_powerRootLift {i j : Fin r} (hij : i ≠ j) (t : F) :
    (kpLocalPowerRootLift τ n hij t)⁻¹ = kpLocalPowerRootLift τ n hij (-t) := by
  have htrans (a : F) : transvectionUnit hij a = GeneralLinear.transvectionUnit i j hij a :=
    Units.ext rfl
  rw [kpLocalPowerRootLift, kpLocalPowerRootLift, ← inv_pow]
  apply pow_eq_of_map_eq_of_central_kernel n (projection τ) τ.ker_projection_le_center
  · exact fun z hz => τ.ker_projection_pow n hA z (MonoidHom.mem_ker.mp hz)
  · simp only [map_inv, projection_sectionMap, htrans, inv_transvectionUnit, mul_neg]

variable (hn : (n : F) ≠ 0)

include hA hn in
private theorem coroot_conj_powerRootLift {i j : Fin r} (hij : i ≠ j) (a : Fˣ) (t : F) :
    kpLocalCorootLift τ n hij a * kpLocalPowerRootLift τ n hij t *
        (kpLocalCorootLift τ n hij a)⁻¹ =
      kpLocalPowerRootLift τ n hij ((a : F) * t * (a : F)) := by
  have hi : kpRootDiagonal i j a i = a := by simp [kpRootDiagonal_apply hij]
  have hj : kpRootDiagonal i j a j = a⁻¹ := by simp [kpRootDiagonal_apply hij, hij.symm]
  have htrans (b : F) : transvectionUnit hij b = GeneralLinear.transvectionUnit i j hij b :=
    Units.ext rfl
  rw [kpLocalPowerRootLift, ← conj_pow, kpLocalPowerRootLift]
  apply pow_eq_of_map_eq_of_central_kernel n (projection τ) τ.ker_projection_le_center
  · exact fun z hz => τ.ker_projection_pow n hA z (MonoidHom.mem_ker.mp hz)
  · rw [map_mul, map_mul, map_inv, projection_sectionMap, projection_sectionMap,
      projection_kpLocalCorootLift τ hn, htrans, htrans, diagonalUnits_conj_transvectionUnit,
      hi, hj, inv_inv]
    congr 1
    ring

/-- In the nonzero root coordinate, the signed Weyl word followed by the
upper root lift factors as an upper root lift, a coroot and a lower root lift. -/
def KPLocalSimpleSignedBruhatStatement : Prop :=
  (∀ a : A, a ^ n = 1) → (n : F) ≠ 0 →
  ∀ {i j : Fin r} (hij : i ≠ j) (a : Fˣ),
    kpLocalWeylRootLift τ n hij (-1) * kpLocalPowerRootLift τ n hij (a : F) =
      kpLocalPowerRootLift τ n hij (-(a : F)⁻¹) * kpLocalCorootLift τ n hij a⁻¹ *
        kpLocalPowerRootLift τ n hij.symm ((a : F)⁻¹)

theorem kpLocalSimpleSignedBruhat : KPLocalSimpleSignedBruhatStatement (n := n) τ := by
  intro hA hn i j hij a
  let X := kpLocalPowerRootLift τ n hij
  let Y := kpLocalPowerRootLift τ n hij.symm
  let W := kpLocalWeylRootLift τ n hij
  let L := kpLocalCorootLift τ n hij
  let t : F := (a : F)
  have hW : W (-1) = (W 1)⁻¹ := by
    have h := kpLocalWeylRootLift_inv_mul τ hA hn hij (1 : Fˣ)
    rw [inv_mul_cancel, inv_one, kpLocalCorootLift] at h
    exact eq_inv_of_mul_eq_one_right h.symm
  have hL : W (-1) * (X t * (Y (-t⁻¹) * X t)) = L a⁻¹ := by
    rw [hW]
    simpa only [W, X, Y, t, L, kpLocalWeylRootLift, Units.val_inv_eq_inv_val] using
      kpLocalWeylRootLift_inv_mul τ hA hn hij a
  have hscale : ((a⁻¹ : Fˣ) : F) * (-t) * ((a⁻¹ : Fˣ) : F) = -t⁻¹ := by
    rw [Units.val_inv_eq_inv_val, show (a : F) = t from rfl, mul_neg,
      inv_mul_cancel₀ a.ne_zero, neg_one_mul]
  have hconj : L a⁻¹ * X (-t) * (L a⁻¹)⁻¹ = X (-t⁻¹) := by
    simpa only [X, L, hscale] using coroot_conj_powerRootLift τ hA hn hij a⁻¹ (-t)
  change W (-1) * X t = X (-t⁻¹) * L a⁻¹ * Y t⁻¹
  calc
    _ = (W (-1) * (X t * (Y (-t⁻¹) * X t))) * (X t)⁻¹ * (Y (-t⁻¹))⁻¹ := by group
    _ = L a⁻¹ * X (-t) * Y t⁻¹ := by
      have hX : (X t)⁻¹ = X (-t) := inv_powerRootLift τ hA hij t
      have hY : (Y (-t⁻¹))⁻¹ = Y t⁻¹ := by
        simpa only [neg_neg] using inv_powerRootLift τ hA hij.symm (-t⁻¹)
      rw [hL, hX, hY]
    _ = (L a⁻¹ * X (-t) * (L a⁻¹)⁻¹) * L a⁻¹ * Y t⁻¹ := by group
    _ = _ := by rw [hconj]

end Langlands.KazhdanPatterson
