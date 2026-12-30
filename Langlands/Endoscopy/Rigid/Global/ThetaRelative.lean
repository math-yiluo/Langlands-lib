import Langlands.Endoscopy.Rigid.Global.ThetaLevel
import Langlands.Endoscopy.Rigid.Global.TateRatios

/-! # Realizing the character evaluations over a splitting field -/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.Theta

open Galois GaloisCohomology Multiplicative

universe u v

variable {F : Type u} [Field F] {i : Index F}
  {A : Type v} [CommGroup A] [MulDistribMulAction Gal(AlgebraicClosure F/F) A]

local notation "Q" => i.level.Quot
local notation "K" => AlgebraicClosure F
local notation "Γ" => Gal(AlgebraicClosure F/F)

/-- Include the units of the splitting field in the algebraic closure. -/
def fromField (i : Index F) : i.fieldˣ →* Kˣ :=
  Units.map (algebraMap i.field K).toMonoidHom

theorem fromField_injective (i : Index F) : Function.Injective (fromField i) :=
  Units.map_injective (algebraMap i.field K).injective

theorem fromField_action [NumberField F] (σ : Γ) (z : i.fieldˣ) :
    fromField i (Units.mapEquiv (i.galEquiv (i.quotient σ)).toRingEquiv.toMulEquiv z) =
      σ • fromField i z := by
  apply Units.ext
  exact quotientEquivGal_mk_apply i.level.subgroup σ _

namespace Splitting

variable {c : Gal(AlgebraicClosure F/F) × Gal(AlgebraicClosure F/F) → A}
  (H : Splitting i c) {X : Type u} [AddCommGroup X] [DistribMulAction i.level.Quot X]
  (R : Presentation i.level.Quot (AlgebraicClosure F) A i.level.order.val X)

include H in
private theorem lift_value (χ : A →* Kˣ) (a : A) : ∃ z : i.fieldˣ, fromField i z = χ a := by
  have hm : (χ a).val ∈ i.field := (IntermediateField.mem_fixedField_iff _ _).mpr fun σ hσ =>
    congrArg Units.val (H.fix σ hσ χ a)
  let y : i.field := ⟨(χ a).val, hm⟩
  have hy : y ≠ 0 := fun h => (χ a).ne_zero (congrArg Subtype.val h)
  exact ⟨Units.mk0 y hy, Units.ext rfl⟩

/-- Evaluate the two-cochain on characters, with values in the finite field extension. -/
def relative (q r : Q) : Multiplicative X →* i.fieldˣ where
  toFun x := (H.lift_value (R.char x) (c (q.out, r.out))).choose
  map_one' := by
    apply fromField_injective i
    rw [Exists.choose_spec (H.lift_value _ _), map_one, map_one]
    rfl
  map_mul' x y := by
    apply fromField_injective i
    rw [Exists.choose_spec (H.lift_value _ _), map_mul (fromField i),
      Exists.choose_spec (H.lift_value _ _), Exists.choose_spec (H.lift_value _ _), map_mul]
    rfl

theorem relative_apply (σ τ : Γ) (x : Multiplicative X) :
    fromField i (H.relative R (i.quotient σ) (i.quotient τ) x) = R.char x (c (σ, τ)) := by
  refine (H.lift_value _ _).choose_spec.trans ?_
  exact congrArg (R.char x) (H.factor _ _ _ _ (Quotient.out_eq _) (Quotient.out_eq _))

theorem relative_one (h : c (1, 1) = 1) : H.relative R 1 1 = 1 := by
  apply MonoidHom.ext
  intro x
  apply fromField_injective i
  have e := H.relative_apply R 1 1 x
  rw [map_one, h, map_one] at e
  exact e.trans (map_one (fromField i)).symm

theorem relative_cocycle [NumberField F]
    (hc : ∀ (σ : Γ) (x : X) (a : A),
      R.char (ofAdd (i.quotient σ • x)) (σ • a) = σ • R.char (ofAdd x) a)
    (h : groupCohomology.IsMulCocycle₂ c) (q r s : Q) (x : X) :
    Units.mapEquiv (i.galEquiv q).toRingEquiv.toMulEquiv
        (H.relative R r s (ofAdd (q⁻¹ • x))) * H.relative R q (r * s) (ofAdd x) =
      H.relative R (q * r) s (ofAdd x) * H.relative R q r (ofAdd x) := by
  have hs : Function.Surjective i.quotient := QuotientGroup.mk_surjective
  obtain ⟨σ, rfl⟩ := hs q
  obtain ⟨τ, rfl⟩ := hs r
  obtain ⟨υ, rfl⟩ := hs s
  apply fromField_injective i
  rw [map_mul (fromField i), map_mul (fromField i), fromField_action,
    ← map_mul i.quotient, ← map_mul i.quotient,
    H.relative_apply, H.relative_apply, H.relative_apply, H.relative_apply,
    ← hc, smul_inv_smul, ← map_mul, ← map_mul, h]

end Splitting
end Langlands.Endoscopy.Rigid.Global.Theta
