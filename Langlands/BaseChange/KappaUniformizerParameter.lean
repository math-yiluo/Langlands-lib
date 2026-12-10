import Langlands.BaseChange.TwistedCharacter.CharacterTwistMultiplicityOne
import Langlands.BaseChange.KappaLift
import Langlands.Group.GL.UnramifiedCharacter

/-! # The uniformizer parameter and its action on representations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Unramified

universe u v

section Uniformizer

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology

set_option hygiene false in
local notation "T" => F.canonicalTopologicalData

/-- A character whose kernel is the order congruence modulo `r`
is the unramified character of its primitive uniformizer parameter. -/
def KappaUniformizerParameterStatement : Prop :=
  ∀ (ϖ : F.Carrierˣ), (T).ord (ϖ : F.Carrier) = 1 →
    ∀ (r : ℕ), 0 < r → ∀ (κ : F.Carrierˣ →* Circle),
      (∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : F.Carrier)) →
      let ζ := Circle.toUnits (κ ϖ)
      Circle.toUnits.comp κ = (T).unramifiedCharacter ζ ∧
        ‖(ζ : ℂ)‖ = 1 ∧ orderOf ζ = r ∧ IsPrimitiveRoot (ζ : ℂ) r

theorem kappaUniformizerParameter : KappaUniformizerParameterStatement.{u} F := by
  intro ϖ hϖ r _ κ hker ζ
  have hvalue (a : F.Carrierˣ) : κ a = κ ϖ ^ (T).ord (a : F.Carrier) := by
    have hzero : (T).ord ((a * ϖ ^ (-(T).ord (a : F.Carrier)) : F.Carrierˣ) : F.Carrier) = 0 := by
      rw [Units.val_mul, (T).ord_mul a.ne_zero (Units.ne_zero _),
        Units.val_zpow_eq_zpow_val, (T).ord_zpow, hϖ, mul_one, add_neg_cancel]
    have h := (hker _).mpr (hzero ▸ dvd_zero (r : ℤ))
    rwa [map_mul, map_zpow, zpow_neg, mul_inv_eq_one] at h
  have hpow (m : ℕ) : (κ ϖ) ^ m = 1 ↔ r ∣ m := by
    rw [← map_pow, hker, Units.val_pow_eq_pow_val, ← zpow_natCast,
      (T).ord_zpow, hϖ, mul_one, Int.natCast_dvd_natCast]
  have ho : orderOf (κ ϖ) = r :=
    Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one ((hpow r).mpr dvd_rfl))
      ((hpow _).mp (pow_orderOf_eq_one _))
  have hinj : Function.Injective Circle.toUnits := fun _ _ h =>
    Subtype.ext (congrArg (fun z : ℂˣ => (z : ℂ)) h)
  have hoζ : orderOf ζ = r :=
    (orderOf_injective Circle.toUnits hinj (κ ϖ)).trans ho
  refine ⟨?_, Circle.norm_coe _, hoζ,
    IsPrimitiveRoot.coe_units_iff.mpr (IsPrimitiveRoot.iff_orderOf.mpr hoζ)⟩
  apply MonoidHom.ext
  intro a
  change Circle.toUnits (κ a) = ζ ^ (T).ord (a : F.Carrier)
  rw [hvalue, map_zpow]

end Uniformizer

section Intertwiner

variable {K : Type u} [Field K] {n : ℕ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {ρ : Representation ℂ (GeneralLinear n K) V} {κ : Kˣ →* Circle}
  {A : Module.End ℂ V}

/-- A nonzero determinant-weighted intertwiner of an irreducible
representation is an actual equivalence from its twist. -/
def IsKappaIntertwiner.twistEquiv (hA : IsKappaIntertwiner κ ρ A)
    (hρ : ρ.IsIrreducible) :
    (twist ((Circle.toUnits.comp κ).comp (determinant (n := n))) ρ).Equiv ρ := by
  letI : ρ.IsIrreducible := hρ
  let e := LinearEquiv.ofBijective A
    (bijective_of_character_twisted (fun g => (κ (determinant g) : ℂ))
      (fun _ => Circle.coe_ne_zero _) A hA.1 hA.2)
  refine Representation.Equiv.mk e (fun g => LinearMap.ext fun x => ?_)
  change A ((κ (determinant g) : ℂ) • ρ g x) = ρ g (A x)
  rw [map_smul]
  exact (LinearMap.congr_fun (hA.2 g) x).symm

@[simp]
theorem IsKappaIntertwiner.twistEquiv_toLinearMap (hA : IsKappaIntertwiner κ ρ A)
    (hρ : ρ.IsIrreducible) : (hA.twistEquiv hρ).toLinearMap = A := rfl

end Intertwiner

end Langlands.BaseChange
