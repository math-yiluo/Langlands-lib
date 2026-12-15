import Langlands.Shimura.PEL.HarrisKottwitzPeriodDescent
import Langlands.Shimura.PEL.HarrisKottwitzPeriodGenerator
import Mathlib.FieldTheory.Finite.Extension

/-! # Matching the geometric and Witt residue maps by a Frobenius shift -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open KottwitzLocal KottwitzUnramified KottwitzDual IsLocalRing
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] periodFraction periodDVR

variable {p r : ℕ} [Fact p.Prime] {k : Type} [Field k]

private theorem compare_finite [CharP k p] {l : Type} [Field l] [Finite l] (a b : l →+* k) :
    ∃ i : ℕ, ∀ x, a x ^ (p ^ i) = b x := by
  let : CharP l p := ⟨fun n => by
    rw [← CharP.cast_eq_zero_iff k p n, ← map_natCast a, map_eq_zero_iff _ a.injective]⟩
  let := ZMod.algebra l p
  let := ZMod.algebra k p
  let := a.toAlgebra
  let : IsScalarTower (ZMod p) l k := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let f : l →ₐ[ZMod p] k := ⟨b, DFunLike.congr_fun
    (Subsingleton.elim (b.comp (algebraMap (ZMod p) l)) (algebraMap (ZMod p) k))⟩
  obtain ⟨i,hi⟩ := FiniteField.exists_forall_apply_eq_pow (ZMod p) p l (f.restrictNormal' l)
  refine ⟨i, fun x => ?_⟩
  have he := hi x
  rw [Nat.card_eq_fintype_card, ZMod.card] at he
  rw [← map_pow, ← he]
  exact f.restrictNormal_commutes l x

variable (U : FrobeniusExtension.{0} p r) (r₀ : ResidueField (geometricIntegers p) →+* k)
local notation "J" => U.field.Carrier
local notation "O" => virtualIntegers U
private local instance (Z : PadicField.{0} p) : CharZero Z.Carrier :=
  Algebra.charZero_of_charZero (Padic p) Z.Carrier

/-- The arithmetic period embedding followed by geometric residue reduction. -/
def geometricPeriodReduction : (O) →+* k := (r₀.comp (residue (geometricIntegers p))).comp
  ((U.embedding.toRingHom.comp (O).subtype).codRestrict (geometricIntegers p) (fun a => a.property))

local notation "α" => geometricPeriodReduction U r₀
local instance geometricPeriodReduction_local : IsLocalHom (α) where
  map_nonunit x hx := by
    let y : geometricIntegers p := ⟨U.embedding x.val,x.property⟩
    have hy : IsUnit y := (residue_ne_zero_iff_isUnit _).mp (by
      intro he
      exact hx.ne_zero (show r₀ (residue _ y) = 0 by rw [he,map_zero]))
    obtain ⟨z,hz⟩ := hy.exists_right_inv
    have he : z.val = U.embedding x.val⁻¹ := by
      rw [map_inv₀]
      exact eq_inv_of_mul_eq_one_right (congrArg Subtype.val hz)
    have hne : x.val ≠ 0 := by
      intro h
      have hy' : y = 0 := Subtype.ext (show U.embedding x.val = 0 by rw [h,map_zero])
      exact hy.ne_zero hy'
    exact isUnit_iff_exists_inv.mpr ⟨⟨x.val⁻¹,show U.embedding x.val⁻¹ ∈ geometricIntegers p by
      rw [← he]; exact z.property⟩,Subtype.ext (mul_inv_cancel₀ hne)⟩

theorem geometricPeriodReduction_frob (x : O) :
    α (integerFrob U x) = (α x) ^ p := by
  rw [← map_pow, ← sub_eq_zero, ← map_sub]
  let z := integerFrob U x - x ^ p
  let y : geometricIntegers p := ⟨U.embedding z.val,z.property⟩
  have hlt : ‖y.val‖ < 1 := by
    change ‖U.embedding (U.frobenius x.val - x.val ^ p)‖ < 1
    rw [map_sub,map_pow,U.arithmetic]
    change ‖(geometricFrobenius p)⁻¹ (U.embedding x.val) - U.embedding x.val ^ p‖ < 1
    simpa only [pow_one] using norm_geometricFrobenius_inv_pow_sub_lt 1 (U.embedding x.val)
      ((mem_geometricIntegers_iff_norm_le_one _).mp x.property)
  change r₀ (residue _ y) = 0
  rw [map_eq_zero_iff _ r₀.injective, residue_eq_zero_iff, mem_maximalIdeal]
  intro hu
  obtain ⟨w,hw⟩ := hu.exists_right_inv
  have hw' := (mem_geometricIntegers_iff_norm_le_one _).mp w.property
  have h := (mul_le_of_le_one_right (norm_nonneg y.val) hw').trans_lt hlt
  rw [← norm_mul, ← Subring.coe_mul,hw,Subring.coe_one,norm_one] at h
  exact lt_irrefl _ h

variable [CharP k p] [Algebra U.field.Carrier (FractionRing (WittVector p k))]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)

theorem exists_periodShift
    (hint : ∀ a : J, a ∈ Set.range (algebraMap O J) ↔ algebraMap J L a ∈ (algebraMap W L).range) :
    ∃ s : ℕ, ∀ x : O, α ((integerFrob U)^[s] x) = periodReduction hint x := by
  let := finite_period_residue U
  let := reduction_local hint
  obtain ⟨s,hs⟩ := compare_finite (p := p) (ResidueField.lift (α)) (ResidueField.lift (periodReduction hint))
  refine ⟨s, fun x => ?_⟩
  have h := hs (residue _ x)
  rw [ResidueField.lift_residue_apply,ResidueField.lift_residue_apply] at h
  rw [← h]
  clear hs h
  induction s with
  | zero => simp
  | succ s ih => rw [Function.iterate_succ_apply', geometricPeriodReduction_frob, ih, pow_succ, pow_mul]

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
