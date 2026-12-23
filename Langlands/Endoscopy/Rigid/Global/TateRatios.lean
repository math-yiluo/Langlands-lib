import Langlands.Endoscopy.Rigid.Global.PlaceRatios
import Langlands.ClassFieldTheory.Global.IdeleCohomology

/-! # Tate's projection to degree-zero divisors in ratio coordinates

Kaletha, *Global rigid inner forms*, §3.1, after mapping the sequence
of S-idèles to the full idèle sequence. A family of idèles with a common
class determines a principal idèle for each difference of two places.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Index

open NumberField Galois GaloisCohomology ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality
open scoped NumberField

universe u

variable {F : Type u} [Field F] [NumberField F]
    (ι : PlaceEmbeddings F (AlgebraicClosure F)) (i : Index F)

local notation "Γ" => Gal(AlgebraicClosure F/F)
local notation "K" => AlgebraicClosure F
local notation "E" => i.field
local notation "J" => IdeleGroup (𝓞 E) E
local notation "C" => IdeleClassGroup (𝓞 E) E

/-- The finite quotient acting on its fixed field. -/
abbrev galEquiv : i.level.Quot ≃* Gal(E/F) := quotientEquivGal i.level.subgroup

/-- Projection to the idèle class group of the finite extension. -/
abbrev classMap : J →* C := QuotientGroup.mk' _

/-- The action on idèles through the finite quotient. -/
def ideleAct : i.level.Quot →* (J ≃* J) :=
  (relativeIdeleAut F E).comp i.galEquiv.toMonoidHom

/-- The corresponding action on idèle classes. -/
def classAct : i.level.Quot →* (C ≃* C) :=
  (relativeIdeleClassAut F E).comp i.galEquiv.toMonoidHom

theorem classMap_act (q : i.level.Quot) (x : J) :
    i.classMap (i.ideleAct q x) = i.classAct q (i.classMap x) := rfl

/-- The middle components of maps of Tate's two sequences, with full idèles. -/
def tateValues : Subgroup (i.PlacesAbove ι → J) where
  carrier := {x | ∀ a b, i.classMap (x a) = i.classMap (x b)}
  one_mem' _ _ := rfl
  mul_mem' {x y} hx hy a b := by simp only [Pi.mul_apply, map_mul, hx a b, hy a b]
  inv_mem' {x} hx a b := by simp only [Pi.inv_apply, map_inv, hx a b]

/-- Idèles indexed by places over `S` and having a common class. -/
abbrev TateValue := ↥(i.tateValues ι)

variable {ι i}

namespace TateValue

theorem class_eq (x : i.TateValue ι) (a b : i.PlacesAbove ι) :
    i.classMap (x.val a) = i.classMap (x.val b) := x.property a b

/-- The element of the field evaluated on `[a] - [b]`. -/
def ratio (x : i.TateValue ι) (a b : i.PlacesAbove ι) : Eˣ :=
  Classical.choose (show ∃ z : Eˣ, IdeleGroup.unitEmbedding (𝓞 E) E z = x.val a / x.val b from
    QuotientGroup.eq_iff_div_mem.mp (x.class_eq a b))

theorem ratio_spec (x : i.TateValue ι) (a b : i.PlacesAbove ι) :
    IdeleGroup.unitEmbedding (𝓞 E) E (x.ratio a b) = x.val a / x.val b :=
  Classical.choose_spec (show ∃ z : Eˣ, IdeleGroup.unitEmbedding (𝓞 E) E z = x.val a / x.val b from
    QuotientGroup.eq_iff_div_mem.mp (x.class_eq a b))

theorem principal_injective : Function.Injective (IdeleGroup.unitEmbedding (𝓞 E) E) := by
  intro a b h
  exact Units.ext (AdeleRing.algebraMap_injective (𝓞 E) E (congrArg Units.val h))

theorem ratio_mul (x y : i.TateValue ι) (a b : i.PlacesAbove ι) :
    (x * y).ratio a b = x.ratio a b * y.ratio a b := by
  apply principal_injective
  rw [ratio_spec, map_mul, ratio_spec, ratio_spec, div_mul_div_comm]
  rfl

theorem ratio_one (a b : i.PlacesAbove ι) : (1 : i.TateValue ι).ratio a b = 1 := by
  apply principal_injective
  rw [ratio_spec, map_one]
  exact div_eq_one.mpr rfl

theorem ratio_div (x : i.TateValue ι) (a b c : i.PlacesAbove ι) :
    x.ratio a c / x.ratio b c = x.ratio a b := by
  apply principal_injective
  rw [map_div, ratio_spec, ratio_spec, ratio_spec, div_div_div_cancel_right]

/-- Restriction to the augmentation kernel, followed by extension to geometric units. -/
def toRatios : i.TateValue ι →* i.PlaceRatios ι where
  toFun x := ⟨fun a b => Units.map (algebraMap E K).toMonoidHom (x.ratio a b), by
    cases isEmpty_or_nonempty (i.PlacesAbove ι) with
    | inl h => exact ⟨1, funext fun a => isEmptyElim a⟩
    | inr h =>
      obtain ⟨c⟩ := h
      refine ⟨fun a => Units.map (algebraMap E K).toMonoidHom (x.ratio a c), ?_⟩
      funext a b
      change Units.map (algebraMap E K).toMonoidHom (x.ratio a c) /
        Units.map (algebraMap E K).toMonoidHom (x.ratio b c) = _
      rw [← map_div, ratio_div]⟩
  map_one' := by
    apply Subtype.ext
    funext a b
    exact (congrArg (Units.map (algebraMap E K).toMonoidHom) (ratio_one a b)).trans (map_one _)
  map_mul' x y := by
    apply Subtype.ext
    funext a b
    exact (congrArg (Units.map (algebraMap E K).toMonoidHom) (ratio_mul x y a b)).trans
      (map_mul _ _ _)

theorem toRatios_val (x : i.TateValue ι) (a b : i.PlacesAbove ι) :
    (toRatios x).val a b = Units.map (algebraMap E K).toMonoidHom (x.ratio a b) := rfl

/-- The action translates both the place index and the idèle. -/
instance (priority := high) action : MulDistribMulAction i.level.Quot (i.TateValue ι) where
  smul q x := ⟨fun a => i.ideleAct q (x.val (i.shift ι q⁻¹ a)), by
    intro a b
    rw [classMap_act, classMap_act, x.class_eq (i.shift ι q⁻¹ a) (i.shift ι q⁻¹ b)]⟩
  one_smul x := by
    refine Subtype.ext (funext fun a => ?_)
    change i.ideleAct 1 (x.val (i.shift ι 1⁻¹ a)) = x.val a
    rw [inv_one, shift_one, map_one]
    rfl
  mul_smul q r x := by
    refine Subtype.ext (funext fun a => ?_)
    change i.ideleAct (q * r) (x.val (i.shift ι (q * r)⁻¹ a)) =
      i.ideleAct q (i.ideleAct r (x.val (i.shift ι r⁻¹ (i.shift ι q⁻¹ a))))
    rw [mul_inv_rev, shift_mul, map_mul]
    rfl
  smul_one q := Subtype.ext (funext fun _ => map_one (i.ideleAct q))
  smul_mul q x y := Subtype.ext (funext fun a =>
    map_mul (i.ideleAct q) (x.val (i.shift ι q⁻¹ a)) (y.val (i.shift ι q⁻¹ a)))

instance (priority := high) : SMul i.level.Quot (i.TateValue ι) := action.toMulAction.toSMul

theorem smul_val (q : i.level.Quot) (x : i.TateValue ι) (a : i.PlacesAbove ι) :
    (q • x).val a = i.ideleAct q (x.val (i.shift ι q⁻¹ a)) := rfl

theorem ratio_smul (q : i.level.Quot) (x : i.TateValue ι) (a b : i.PlacesAbove ι) :
    (q • x).ratio a b =
      Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv
        (x.ratio (i.shift ι q⁻¹ a) (i.shift ι q⁻¹ b)) := by
  apply principal_injective
  rw [ratio_spec, smul_val, smul_val, ← map_div, ← ratio_spec]
  exact ideleEquiv_diagonal (i.galEquiv q).toRingEquiv _

theorem toRatios_smul (σ : Γ) (x : i.TateValue ι) :
    toRatios (i.quotient σ • x) = σ • toRatios x := by
  refine Subtype.ext (funext fun a => funext fun b => ?_)
  rw [PlaceRatios.smul_val, toRatios_val, toRatios_val, ratio_smul]
  apply Units.ext
  exact quotientEquivGal_mk_apply i.level.subgroup σ _

end TateValue

end Langlands.Endoscopy.Rigid.Global.Index
