import Langlands.Shimura.Unitary.Similitude
import Langlands.TraceFormula.TwistedOrbital
import Langlands.JacquetLanglands.RegularDivisionCentralizer
import Mathlib.Algebra.Group.Commute.Units
import Mathlib.Tactic.NoncommRing

/-! # The norm and the twisted centralizer of an algebra with involution -/

noncomputable section

set_option autoImplicit false

open Langlands.TraceFormula

namespace Langlands.Shimura.AlgebraInvolution

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A] (σ : AlgebraInvolution k A)

/-- The order-two twisted norm of a unit for the automorphism `x ↦ σ(x)⁻¹`. -/
def twistedNorm (δ : Aˣ) : Aˣ := δ * σ.inverseUnits δ

private theorem inverseUnits_apply_apply (x : Aˣ) : σ.inverseUnits (σ.inverseUnits x) = x := by
  change σ.units ((σ.units x⁻¹)⁻¹) = x
  rw [← units_inv, inv_inv, units_units]

/-- The twisted norm changes by ordinary conjugation under twisted conjugation. -/
theorem twistedNorm_twistedConj (x δ : Aˣ) :
    σ.twistedNorm (twistedConj σ.inverseUnits x δ) = x⁻¹ * σ.twistedNorm δ * x := by
  rw [twistedNorm, twistedConj_apply, _root_.map_mul, _root_.map_mul, _root_.map_inv,
    inverseUnits_apply_apply]
  unfold twistedNorm
  group

variable (δ : Aˣ)

/-- The original involution followed by inner conjugation by `δ`, on the algebra. -/
def twistLinear : A →ₗ[k] A where
  toFun x := δ.val * σ x * (δ⁻¹ : Aˣ).val
  map_add' x y := by simp only [apply_add, mul_add, add_mul]
  map_smul' r x := by simp only [apply_smul, mul_smul_comm, smul_mul_assoc, RingHom.id_apply]

@[simp] theorem twistLinear_apply (x : A) :
    σ.twistLinear δ x = δ.val * σ x * (δ⁻¹ : Aˣ).val := rfl

private theorem twistLinear_one : σ.twistLinear δ 1 = 1 := by
  rw [twistLinear_apply, apply_one, mul_one, Units.mul_inv]

private theorem twistLinear_mul (x y : A) :
    σ.twistLinear δ (x * y) = σ.twistLinear δ y * σ.twistLinear δ x := by
  simp only [twistLinear_apply, apply_mul]
  symm
  calc
    _ = δ.val * σ y * ((δ⁻¹ : Aˣ).val * δ.val) * σ x * (δ⁻¹ : Aˣ).val := by noncomm_ring
    _ = _ := by rw [Units.inv_mul, mul_one, mul_assoc (δ.val) (σ y) (σ x)]

private theorem twistLinear_sq (x : A) :
    σ.twistLinear δ (σ.twistLinear δ x) =
      (σ.twistedNorm δ).val * x * ((σ.twistedNorm δ)⁻¹ : Aˣ).val := by
  simp only [twistLinear_apply, apply_mul, apply_apply]
  change δ.val * (σ (δ⁻¹ : Aˣ).val * (x * σ δ.val)) * (δ⁻¹ : Aˣ).val =
    (δ.val * σ (δ⁻¹ : Aˣ).val) * x * (σ δ.val * (δ⁻¹ : Aˣ).val)
  noncomm_ring

/-- The map `twistLinear` sends the norm to its inverse. -/
theorem twistLinear_twistedNorm :
    σ.twistLinear δ (σ.twistedNorm δ).val = ((σ.twistedNorm δ)⁻¹ : Aˣ).val := by
  change δ.val * σ (δ.val * σ (δ⁻¹ : Aˣ).val) * (δ⁻¹ : Aˣ).val =
    σ δ.val * (δ⁻¹ : Aˣ).val
  rw [apply_mul, apply_apply, ← mul_assoc, Units.mul_inv, one_mul]

/-- The ordinary centralizer algebra of the twisted norm. -/
abbrev normCentralizer : Subalgebra k A := Subalgebra.centralizer k {(σ.twistedNorm δ).val}

/-- The norm centralizer algebra consists of the elements commuting with the norm. -/
theorem mem_normCentralizer_iff (x : A) :
    x ∈ σ.normCentralizer δ ↔ Commute x (σ.twistedNorm δ).val := by
  rw [Subalgebra.mem_centralizer_iff]
  constructor
  · intro h
    exact (h _ (Set.mem_singleton _)).symm
  · intro h a ha
    obtain rfl := Set.mem_singleton_iff.mp ha
    exact h.symm.eq

/-- The map from the units of the norm centralizer algebra to the ambient units. -/
def normCentralizerUnitsVal : (σ.normCentralizer δ)ˣ →* Aˣ :=
  Units.map (σ.normCentralizer δ).val.toMonoidHom

theorem normCentralizerUnitsVal_injective :
    Function.Injective (σ.normCentralizerUnitsVal δ) :=
  Units.map_injective Subtype.val_injective

/-- Every ambient unit commuting with the norm is a unit of the centralizer algebra. -/
def normCentralizerUnitsOfCommute (x : Aˣ) (hx : Commute x (σ.twistedNorm δ)) :
    (σ.normCentralizer δ)ˣ where
  val := ⟨x.val, (mem_normCentralizer_iff σ δ _).mpr hx.units_val⟩
  inv := ⟨(x⁻¹ : Aˣ).val, (mem_normCentralizer_iff σ δ _).mpr hx.inv_left.units_val⟩
  val_inv := Subtype.ext x.val_inv
  inv_val := Subtype.ext x.inv_val

@[simp] theorem normCentralizerUnitsVal_ofCommute (x : Aˣ) (hx : Commute x (σ.twistedNorm δ)) :
    σ.normCentralizerUnitsVal δ (σ.normCentralizerUnitsOfCommute δ x hx) = x :=
  Units.ext rfl

/-- An element fixed by `twistLinear` commutes with the twisted norm. -/
theorem commute_twistedNorm_of_twistLinear_eq (x : A) (hx : σ.twistLinear δ x = x) :
    Commute x (σ.twistedNorm δ).val := by
  have h := twistLinear_sq σ δ x
  rw [hx, hx] at h
  show x * (σ.twistedNorm δ).val = (σ.twistedNorm δ).val * x
  calc
    _ = ((σ.twistedNorm δ).val * x * ((σ.twistedNorm δ)⁻¹ : Aˣ).val) *
        (σ.twistedNorm δ).val := by rw [← h]
    _ = _ := by rw [mul_assoc ((σ.twistedNorm δ).val * x), Units.inv_mul, mul_one]

private theorem twistLinear_mem_normCentralizer {x : A} (hx : x ∈ σ.normCentralizer δ) :
    σ.twistLinear δ x ∈ σ.normCentralizer δ := by
  rw [mem_normCentralizer_iff] at hx ⊢
  apply Commute.units_inv_right_iff.mp
  have h := congrArg (σ.twistLinear δ) hx.eq
  rw [twistLinear_mul, twistLinear_mul, twistLinear_twistedNorm] at h
  exact h.symm

/-- On the centralizer of the norm, the twisted multiplication-reversing map is an
involution. Its square is conjugation by the norm, which acts trivially there. -/
def normCentralizerInvolution : AlgebraInvolution k (σ.normCentralizer δ) where
  linear :=
    { toFun := fun x => ⟨σ.twistLinear δ x, twistLinear_mem_normCentralizer σ δ x.2⟩
      map_add' := fun x y => Subtype.ext (map_add (σ.twistLinear δ) x.val y.val)
      map_smul' := fun r x => Subtype.ext (map_smul (σ.twistLinear δ) r x.val) }
  map_one := Subtype.ext (twistLinear_one σ δ)
  map_mul x y := Subtype.ext (twistLinear_mul σ δ x.val y.val)
  involutive x := Subtype.ext (by
    change σ.twistLinear δ (σ.twistLinear δ x.val) = x.val
    rw [twistLinear_sq, ((mem_normCentralizer_iff σ δ x.val).mp x.2).symm.eq, mul_assoc,
      Units.mul_inv, mul_one])

/-- A twisted centralizer element commutes with the norm and satisfies the unitary equation
for the restricted involution. -/
theorem mem_twistedCentralizer_iff_norm (x : Aˣ) :
    x ∈ twistedCentralizer σ.inverseUnits δ ↔
      Commute x (σ.twistedNorm δ) ∧ x.val * σ.twistLinear δ x.val = 1 := by
  have hunit : x⁻¹ * δ * σ.inverseUnits x = δ ↔
      x * (δ * σ.units x * δ⁻¹) = 1 := by
    change x⁻¹ * δ * σ.units x⁻¹ = δ ↔ _
    rw [units_inv]
    constructor
    · intro h
      have he : δ = x * δ * σ.units x := by
        calc
          δ = x * (x⁻¹ * δ * (σ.units x)⁻¹) * σ.units x := by group
          _ = _ := by rw [h]
      calc
        _ = (x * δ * σ.units x) * δ⁻¹ := by group
        _ = 1 := by rw [← he, mul_inv_cancel]
    · intro h
      have he : x = δ * (σ.units x)⁻¹ * δ⁻¹ :=
        (eq_inv_iff_mul_eq_one.mpr h).trans (by group)
      calc
        _ = x⁻¹ * (δ * (σ.units x)⁻¹ * δ⁻¹) * δ := by group
        _ = δ := by rw [← he, inv_mul_cancel, one_mul]
  constructor
  · intro h
    have he := congrArg (σ.twistedNorm) (show twistedConj σ.inverseUnits x δ = δ from h)
    rw [twistedNorm_twistedConj, mul_assoc, inv_mul_eq_iff_eq_mul] at he
    exact ⟨he.symm, congrArg Units.val (hunit.mp h)⟩
  · rintro ⟨_, h⟩
    exact hunit.mpr (Units.ext h)

private def twistedCentralizerToUnitary (x : twistedCentralizer σ.inverseUnits δ) :
    (σ.normCentralizerInvolution δ).unitary := by
  have hx := (mem_twistedCentralizer_iff_norm σ δ x.val).mp x.2
  let y := σ.normCentralizerUnitsOfCommute δ x.val hx.1
  refine ⟨y, ((σ.normCentralizerInvolution δ).mem_unitary_iff y).mpr ?_⟩
  exact Subtype.ext hx.2

/-- The twisted centralizer in the units is the unitary group of the norm centralizer
algebra with its restricted involution. -/
def twistedCentralizerUnitaryEquiv :
    twistedCentralizer σ.inverseUnits δ ≃* (σ.normCentralizerInvolution δ).unitary where
  toFun := twistedCentralizerToUnitary σ δ
  invFun x := by
    let y := σ.normCentralizerUnitsVal δ x.val
    refine ⟨y, (mem_twistedCentralizer_iff_norm σ δ y).mpr ⟨?_, ?_⟩⟩
    · exact Commute.units_of_val ((mem_normCentralizer_iff σ δ _).mp x.val.val.2)
    · exact congrArg Subtype.val (((σ.normCentralizerInvolution δ).mem_unitary_iff x.val).mp x.2)
  left_inv x := Subtype.ext (Units.ext rfl)
  right_inv x := Subtype.ext (Units.ext (Subtype.ext rfl))
  map_mul' x y := Subtype.ext (Units.ext (Subtype.ext rfl))

private def twistUnit (x : Aˣ) : Aˣ := δ * σ.units x * δ⁻¹

private theorem twistUnit_mul (x y : Aˣ) :
    σ.twistUnit δ (x * y) = σ.twistUnit δ y * σ.twistUnit δ x := by
  unfold twistUnit
  rw [units_mul]
  group

private theorem twistUnit_inv (x : Aˣ) :
    σ.twistUnit δ x⁻¹ = (σ.twistUnit δ x)⁻¹ := by
  unfold twistUnit
  rw [units_inv]
  group

private theorem twistedNorm_mul_left (t : Aˣ) :
    σ.twistedNorm (t * δ) = t * (σ.twistUnit δ t)⁻¹ * σ.twistedNorm δ := by
  rw [twistedNorm, _root_.map_mul]
  change t * δ * (σ.units t⁻¹ * σ.inverseUnits δ) = _
  rw [units_inv]
  unfold twistUnit twistedNorm
  group

/-- Left multiplication preserves the twisted norm precisely for the units fixed by the
multiplication-reversing map twisted by `δ`. -/
theorem twistedNorm_mul_left_eq_iff (t : Aˣ) :
    σ.twistedNorm (t * δ) = σ.twistedNorm δ ↔ σ.twistLinear δ t.val = t.val := by
  rw [twistedNorm_mul_left]
  constructor
  · intro h
    have h' : t * (σ.twistUnit δ t)⁻¹ = 1 :=
      mul_right_cancel (h.trans (one_mul _).symm)
    exact congrArg Units.val (mul_inv_eq_one.mp h').symm
  · intro h
    have ht : σ.twistUnit δ t = t := Units.ext h
    rw [ht, mul_inv_cancel, one_mul]

private theorem twistedConj_commuting_fixed_mul (x t : Aˣ) (hxt : Commute x t) :
    twistedConj σ.inverseUnits x (t * δ) = t * twistedConj σ.inverseUnits x δ := by
  simp only [twistedConj_apply]
  rw [← mul_assoc x⁻¹ t δ, hxt.inv_left.eq]
  group

/-- In a norm fibre with commutative centralizer, the twisted centralizer
subgroup in the ambient units is independent of the chosen point. -/
theorem twistedCentralizer_mul_left_eq_of_fixed
    (hC : ∀ x y : Aˣ, Commute x (σ.twistedNorm δ) → Commute y (σ.twistedNorm δ) → Commute x y)
    (t : Aˣ) (ht : σ.twistLinear δ t.val = t.val) :
    twistedCentralizer σ.inverseUnits (t * δ) = twistedCentralizer σ.inverseUnits δ := by
  have htN : Commute t (σ.twistedNorm δ) :=
    Commute.units_of_val (commute_twistedNorm_of_twistLinear_eq σ δ t.val ht)
  have hnorm := (twistedNorm_mul_left_eq_iff σ δ t).mpr ht
  ext x
  constructor
  · intro hx
    have hxn := ((mem_twistedCentralizer_iff_norm σ (t * δ) x).mp hx).1
    rw [hnorm] at hxn
    change twistedConj σ.inverseUnits x (t * δ) = t * δ at hx
    rw [twistedConj_commuting_fixed_mul σ δ x t (hC x t hxn htN)] at hx
    exact mul_left_cancel hx
  · intro hx
    have hxn := ((mem_twistedCentralizer_iff_norm σ δ x).mp hx).1
    change twistedConj σ.inverseUnits x (t * δ) = t * δ
    rw [twistedConj_commuting_fixed_mul σ δ x t (hC x t hxn htN)]
    exact congrArg (t * ·) (show twistedConj σ.inverseUnits x δ = δ from hx)

private theorem units_apply_eq_inv_of_unitary {a : Aˣ} (ha : a ∈ σ.unitary) :
    σ.units a = a⁻¹ := by
  have h : a * σ.units a = 1 := Units.ext (by
    rw [Units.val_mul, Units.val_one]
    exact (σ.mem_unitary_iff a).mp ha)
  calc
    σ.units a = a⁻¹ * (a * σ.units a) := by group
    _ = a⁻¹ := by rw [h, mul_one]

/-- The involution preserves the ordinary centralizer of a unitary element. -/
theorem units_commute_of_commute_unitary {a x : Aˣ} (ha : a ∈ σ.unitary) (hx : Commute x a) :
    Commute (σ.units x) a := by
  have h := congrArg σ.units hx.eq
  rw [units_mul, units_mul, units_apply_eq_inv_of_unitary σ ha] at h
  have h' : Commute (σ.units x) a⁻¹ := h.symm
  simpa only [inv_inv] using h'.inv_right

/-- On the commutative centralizer of a unitary norm, the twisted involution restricts
to the original involution on units. -/
theorem twistLinear_eq_apply_of_norm_mem_unitary
    (hC : ∀ x y : Aˣ, Commute x (σ.twistedNorm δ) → Commute y (σ.twistedNorm δ) → Commute x y)
    (ha : σ.twistedNorm δ ∈ σ.unitary) (x : Aˣ) (hx : Commute x (σ.twistedNorm δ)) :
    σ.twistLinear δ x.val = σ x.val := by
  let a := σ.twistedNorm δ
  have ha_inv : σ.units a = a⁻¹ := σ.units_apply_eq_inv_of_unitary ha
  have hd : Commute δ a := by
    have he : δ * σ.units a * δ⁻¹ = a⁻¹ := Units.ext (twistLinear_twistedNorm σ δ)
    rw [ha_inv] at he
    have hc : Commute δ a⁻¹ := by
      show δ * a⁻¹ = a⁻¹ * δ
      apply mul_right_cancel (b := δ⁻¹)
      rw [he, mul_assoc, mul_inv_cancel, mul_one]
    simpa only [inv_inv] using hc.inv_right
  have hxs : Commute (σ.units x) a := σ.units_commute_of_commute_unitary ha hx
  have he : δ * σ.units x * δ⁻¹ = σ.units x := by
    rw [(hC δ (σ.units x) hd hxs).eq, mul_assoc, mul_inv_cancel, mul_one]
  exact congrArg Units.val he

/-- If the norm is itself unitary and its ordinary centralizer is commutative,
the twisted centralizer equals the ordinary unitary centralizer of the norm. -/
theorem twistedCentralizer_eq_unitaryCentralizer_of_norm_mem_unitary
    (hC : ∀ x y : Aˣ, Commute x (σ.twistedNorm δ) → Commute y (σ.twistedNorm δ) → Commute x y)
    (ha : σ.twistedNorm δ ∈ σ.unitary) :
    twistedCentralizer σ.inverseUnits δ =
      σ.unitary ⊓ Subgroup.centralizer {(σ.twistedNorm δ)} := by
  ext x
  rw [mem_twistedCentralizer_iff_norm, Subgroup.mem_inf, Subgroup.mem_centralizer_singleton_iff,
    σ.mem_unitary_iff]
  constructor
  · rintro ⟨hx, h⟩
    rw [σ.twistLinear_eq_apply_of_norm_mem_unitary δ hC ha x hx] at h
    exact ⟨h, hx⟩
  · rintro ⟨h, hx⟩
    exact ⟨hx, by rw [σ.twistLinear_eq_apply_of_norm_mem_unitary δ hC ha x hx]; exact h⟩

/-- Inside one norm fibre, twisted conjugacy is the relation obtained by multiplying by the
inverse of the involution norm of a unit in the ordinary centralizer. -/
theorem isTwistedConjugate_mul_left_iff (t : Aˣ) (ht : σ.twistLinear δ t.val = t.val) :
    IsTwistedConjugate ⊤ σ.inverseUnits δ (t * δ) ↔
      ∃ x : Aˣ, Commute x (σ.twistedNorm δ) ∧
        t = (δ * σ.units x * δ⁻¹ * x)⁻¹ := by
  have hnorm := (twistedNorm_mul_left_eq_iff σ δ t).mpr ht
  have hconj (x : Aˣ) :
      twistedConj σ.inverseUnits x δ = (δ * σ.units x * δ⁻¹ * x)⁻¹ * δ := by
    change x⁻¹ * δ * σ.units x⁻¹ = _
    rw [units_inv]
    group
  constructor
  · rintro ⟨x, _, hx⟩
    change twistedConj σ.inverseUnits x δ = t * δ at hx
    have hn := congrArg (σ.twistedNorm) hx
    rw [twistedNorm_twistedConj, hnorm, mul_assoc, inv_mul_eq_iff_eq_mul] at hn
    exact ⟨x, hn.symm, mul_right_cancel (hx.symm.trans (hconj x))⟩
  · rintro ⟨x, _, hx⟩
    exact ⟨x, Subgroup.mem_top x, (hconj x).trans (congrArg (· * δ) hx.symm)⟩

/-- On a norm fibre with commutative centralizer, two fixed-unit translates are
twisted conjugate exactly when their quotient is an inverse involution norm. -/
theorem isTwistedConjugate_fixedUnit_mul_iff
    (hC : ∀ x y : Aˣ, Commute x (σ.twistedNorm δ) → Commute y (σ.twistedNorm δ) → Commute x y)
    (t u : Aˣ) (ht : σ.twistLinear δ t.val = t.val) (hu : σ.twistLinear δ u.val = u.val) :
    IsTwistedConjugate ⊤ σ.inverseUnits (t * δ) (u * δ) ↔
      ∃ x : Aˣ, Commute x (σ.twistedNorm δ) ∧ t⁻¹ * u = (δ * σ.units x * δ⁻¹ * x)⁻¹ := by
  have hcomm (x : Aˣ) (hx : σ.twistLinear δ x.val = x.val) : Commute x (σ.twistedNorm δ) :=
    Commute.units_of_val (commute_twistedNorm_of_twistLinear_eq σ δ x.val hx)
  have hfix : σ.twistLinear δ (t⁻¹ * u).val = (t⁻¹ * u).val := by
    change (σ.twistUnit δ (t⁻¹ * u)).val = (t⁻¹ * u).val
    have ht' : σ.twistUnit δ t = t := Units.ext ht
    have hu' : σ.twistUnit δ u = u := Units.ext hu
    rw [twistUnit_mul, twistUnit_inv, ht', hu', (hC u t (hcomm u hu) (hcomm t ht)).inv_right.eq]
  have hmove (x : Aˣ) (hx : Commute x (σ.twistedNorm δ)) :
      twistedConj σ.inverseUnits x (t * δ) = t * twistedConj σ.inverseUnits x δ := by
    exact twistedConj_commuting_fixed_mul σ δ x t (hC x t hx (hcomm t ht))
  have hnormT := (twistedNorm_mul_left_eq_iff σ δ t).mpr ht
  have hnormU := (twistedNorm_mul_left_eq_iff σ δ u).mpr hu
  have hnormQ := (twistedNorm_mul_left_eq_iff σ δ (t⁻¹ * u)).mpr hfix
  rw [← isTwistedConjugate_mul_left_iff σ δ (t⁻¹ * u) hfix]
  constructor
  · rintro ⟨x, _, hx⟩
    change twistedConj σ.inverseUnits x (t * δ) = u * δ at hx
    have hn := congrArg (σ.twistedNorm) hx
    rw [twistedNorm_twistedConj, hnormT, hnormU, mul_assoc, inv_mul_eq_iff_eq_mul] at hn
    refine ⟨x, Subgroup.mem_top x, ?_⟩
    rw [hmove x hn.symm] at hx
    calc
      twistedConj σ.inverseUnits x δ = t⁻¹ * (t * twistedConj σ.inverseUnits x δ) := by group
      _ = (t⁻¹ * u) * δ := by rw [hx, mul_assoc]
  · rintro ⟨x, _, hx⟩
    change twistedConj σ.inverseUnits x δ = (t⁻¹ * u) * δ at hx
    have hn := congrArg (σ.twistedNorm) hx
    rw [twistedNorm_twistedConj, hnormQ, mul_assoc, inv_mul_eq_iff_eq_mul] at hn
    refine ⟨x, Subgroup.mem_top x, ?_⟩
    change twistedConj σ.inverseUnits x (t * δ) = u * δ
    rw [hmove x hn.symm, hx]
    group

end Langlands.Shimura.AlgebraInvolution

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.JacquetLanglands

variable {E F A : Type} [Field E] [Field F] [DivisionRing A] [Algebra E A] [Algebra F A]
  [FiniteDimensional F A] [Algebra.IsCentral F A] (σ : AlgebraInvolution E A)

/-- If the twisted norm is regular in a central division algebra, its twisted
centralizer is commutative. -/
theorem twistedCentralizer_mul_comm_of_regular_norm (δ : Aˣ)
    (hreg : IsRegular F A (σ.twistedNorm δ))
    (x y : twistedCentralizer σ.inverseUnits δ) : x * y = y * x := by
  have hmem (z : twistedCentralizer σ.inverseUnits δ) :
      z.val ∈ divisionCentralizer (σ.twistedNorm δ) := by
    rw [divisionCentralizer_eq_centralizer, Subgroup.mem_centralizer_singleton_iff]
    exact ((mem_twistedCentralizer_iff_norm σ δ z.val).mp z.2).1.eq
  let x' : divisionCentralizer (σ.twistedNorm δ) := ⟨x.val, hmem x⟩
  let y' : divisionCentralizer (σ.twistedNorm δ) := ⟨y.val, hmem y⟩
  have h := congrArg Subtype.val (divisionCentralizer_mul_comm F A hreg x' y')
  exact Subtype.ext h

end Langlands.Shimura.AlgebraInvolution
