import Langlands.Ngo.Local.TameLeading

/-! # Leading terms under rotation of the parameter -/

noncomputable section

namespace Langlands.Ngo.Local

open Langlands.LocalField.TameLaurent Multiplicative PowerSeries

universe u v

variable {K : Type u} {L : Type v} [Field K] [Field L]
  [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
  [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
  [FiniteDimensional (LaurentSeries K) L] (c : Coordinates K L)

private theorem unit_order_lead (a : PowerSeries K) (ha : IsUnit a) :
    (HahnSeries.ofPowerSeries ℤ K a).order = 0 ∧
    (HahnSeries.ofPowerSeries ℤ K a).leadingCoeff = constantCoeff a := by
  have h0 : (HahnSeries.ofPowerSeries ℤ K a).coeff 0 = constantCoeff a := by
    simp [PowerSeries.coeff_coe, PowerSeries.coeff_zero_eq_constantCoeff]
  have h : (HahnSeries.ofPowerSeries ℤ K a).order = 0 := by
    refine le_antisymm (HahnSeries.order_le_of_coeff_ne_zero (by
      rw [h0]
      exact (ha.map constantCoeff).ne_zero)) ?_
    apply (HahnSeries.le_order_iff_forall (ha.map (HahnSeries.ofPowerSeries ℤ K)).ne_zero).mpr
    intro i hi
    rw [PowerSeries.coeff_coe, ite_eq_left hi]
  exact ⟨h, by rw [HahnSeries.leadingCoeff_eq, h, h0]⟩

theorem tame_parameter_spec :
    (tameOrder c (tameParameter c)).toAdd = 1 ∧ tameLeading c (tameParameter c) = 1 := by
  have hu : c.fieldEquiv c.u = HahnSeries.single 1 1 := by
    rw [c.map_u, LaurentSeries.coe_algebraMap, HahnSeries.ofPowerSeries_X]
  constructor
  · change (c.fieldEquiv c.u).order = 1
    rw [hu, HahnSeries.order_single one_ne_zero]
  · apply Units.ext
    change (c.fieldEquiv c.u).leadingCoeff = 1
    rw [hu, HahnSeries.leadingCoeff_of_single]

theorem tame_constant_spec (a : Kˣ) :
    tameOrder c (tameConstant K L a) = 1 ∧ tameLeading c (tameConstant K L a) = a := by
  have h := unit_order_lead (C a.val) (a.isUnit.map C)
  have he : c.fieldEquiv (tameConstant K L a).val = HahnSeries.ofPowerSeries ℤ K (C a.val) := by
    change c.fieldEquiv (algebraMap (PowerSeries K) L (C a.val)) = _
    rw [c.base_map, expand_C, LaurentSeries.coe_algebraMap]
  constructor
  · change (c.fieldEquiv (tameConstant K L a).val).order = 0
    rw [he, h.1]
  · apply Units.ext
    change (c.fieldEquiv (tameConstant K L a).val).leadingCoeff = a.val
    rw [he, h.2, constantCoeff_C]

theorem tame_integral_spec (a : (integralClosure (PowerSeries K) L)ˣ) :
    tameOrder c (integralUnit K L a) = 1 ∧ tameLeading c (integralUnit K L a) = tameResidue c a := by
  have h := unit_order_lead _ (a.isUnit.map c.integerEquiv)
  constructor
  · change (c.fieldEquiv a.val.val).order = 0
    rw [← c.integer_map, LaurentSeries.coe_algebraMap, h.1]
  · apply Units.ext
    change (c.fieldEquiv a.val.val).leadingCoeff = constantCoeff (c.integerEquiv a.val)
    rw [← c.integer_map, LaurentSeries.coe_algebraMap, h.2]

theorem tameOrder_one_iff (x : Lˣ) : tameOrder c x = 1 ↔ ∃ a, integralUnit K L a = x := by
  constructor
  · intro hx
    let f := c.fieldEquiv x.val
    change f.order = 0 at hx
    have hp : IsUnit f.powerSeriesPart := by
      apply isUnit_iff_constantCoeff.mpr
      rw [← coeff_zero_eq_constantCoeff, LaurentSeries.powerSeriesPart_coeff, Nat.cast_zero, add_zero]
      exact isUnit_iff_ne_zero.mpr (HahnSeries.coeff_order_eq_zero.not.mpr (by simp [f]))
    let a := c.integerEquiv.symm f.powerSeriesPart
    have ha : IsUnit a := hp.map c.integerEquiv.symm
    refine ⟨ha.unit, Units.ext (c.fieldEquiv.injective ?_)⟩
    change c.fieldEquiv a.val = f
    rw [← c.integer_map, LaurentSeries.coe_algebraMap, show c.integerEquiv a = f.powerSeriesPart from
      c.integerEquiv.apply_symm_apply _]
    have hd := LaurentSeries.single_order_mul_powerSeriesPart f
    rw [hx, HahnSeries.single_zero_one, one_mul] at hd
    exact hd
  · rintro ⟨a, rfl⟩
    exact (tame_integral_spec c a).1

variable {c} {ζ : Kˣ} {σ : L ≃ₐ[LaurentSeries K] L}

private theorem integral_rotation (hσ : IsGenerator c ζ σ)
    (a : (integralClosure (PowerSeries K) L)ˣ) :
    tameOrder c (Units.map σ.toMonoidHom (integralUnit K L a)) = 1 ∧
    tameLeading c (Units.map σ.toMonoidHom (integralUnit K L a)) = tameResidue c a := by
  let b : integralClosure (PowerSeries K) L :=
    ⟨σ a.val.val, a.val.property.map (σ.restrictScalars (PowerSeries K)).toAlgHom⟩
  have hb : constantCoeff (c.integerEquiv b) = constantCoeff (c.integerEquiv a.val) := by
    simpa only [coeff_zero_eq_constantCoeff, pow_zero, one_mul] using hσ.2.2.2 a.val 0
  have hu : IsUnit (c.integerEquiv b) := by
    rw [isUnit_iff_constantCoeff, hb]
    exact (a.isUnit.map c.integerEquiv).map constantCoeff
  have h := unit_order_lead _ hu
  constructor
  · change (c.fieldEquiv b.val).order = 0
    rw [← c.integer_map, LaurentSeries.coe_algebraMap, h.1]
  · apply Units.ext
    change (c.fieldEquiv b.val).leadingCoeff = constantCoeff (c.integerEquiv a.val)
    rw [← c.integer_map, LaurentSeries.coe_algebraMap, h.2, hb]

theorem tame_parameter_rotation (hσ : IsGenerator c ζ σ) :
    Units.map σ.toMonoidHom (tameParameter c) = tameConstant K L ζ * tameParameter c :=
  Units.ext hσ.2.2.1

omit [FiniteDimensional (LaurentSeries K) L] in
theorem tame_constant_rotation (σ : L ≃ₐ[LaurentSeries K] L) (a : Kˣ) :
    Units.map σ.toMonoidHom (tameConstant K L a) = tameConstant K L a :=
  Units.ext ((σ.restrictScalars (PowerSeries K)).commutes (C a.val))

theorem tame_parameter_zpow (c : Coordinates K L) (m : ℤ) :
    tameOrder c (tameParameter c ^ m) = ofAdd m ∧ tameLeading c (tameParameter c ^ m) = 1 := by
  constructor
  · rw [map_zpow]
    apply toAdd.injective
    rw [toAdd_zpow, (tame_parameter_spec c).1, zsmul_eq_mul, mul_one]
    rfl
  · rw [map_zpow, (tame_parameter_spec c).2, one_zpow]

theorem tame_factor (c : Coordinates K L) (x : Lˣ) :
    ∃ a, x = tameParameter c ^ (tameOrder c x).toAdd * integralUnit K L a := by
  let m := (tameOrder c x).toAdd
  have he : tameOrder c ((tameParameter c ^ m)⁻¹ * x) = 1 := by
    rw [map_mul, map_inv, (tame_parameter_zpow c m).1]
    exact inv_mul_cancel _
  obtain ⟨a, ha⟩ := (tameOrder_one_iff c _).mp he
  exact ⟨a, by rw [ha, mul_inv_cancel_left]⟩

theorem tame_rotation (hσ : IsGenerator c ζ σ) (x : Lˣ) :
    tameOrder c (Units.map σ.toMonoidHom x) = tameOrder c x ∧
    tameLeading c (Units.map σ.toMonoidHom x) = ζ ^ (tameOrder c x).toAdd * tameLeading c x := by
  let m := (tameOrder c x).toAdd
  obtain ⟨a, ha⟩ := tame_factor c x
  have hl : tameLeading c x = tameResidue c a := by
    conv => lhs; rw [ha, map_mul, (tame_parameter_zpow c _).2, one_mul, (tame_integral_spec c a).2]
  have hr : Units.map σ.toMonoidHom x = tameConstant K L ζ ^ m * tameParameter c ^ m *
      Units.map σ.toMonoidHom (integralUnit K L a) := by
    conv => lhs; rw [ha, map_mul, map_zpow, tame_parameter_rotation hσ, mul_zpow]
  rw [hr, map_mul, map_mul, map_zpow, (tame_constant_spec c ζ).1, one_zpow,
    (tame_parameter_zpow c m).1, (integral_rotation hσ a).1, one_mul, mul_one,
    map_mul, map_mul, map_zpow, (tame_constant_spec c ζ).2, (tame_parameter_zpow c m).2,
    (integral_rotation hσ a).2, mul_one, hl]
  exact ⟨rfl, rfl⟩

theorem tameLeading_spec : TameLeadingStatement.{u,v} := by
  intro K L _ _ _ _ _ _ c
  exact ⟨(tame_parameter_spec c).1, (tame_parameter_spec c).2, tame_constant_spec c,
    tameOrder_one_iff c, fun a => (tame_integral_spec c a).2, fun _ σ hσ =>
      ⟨tame_parameter_rotation hσ, tame_constant_rotation σ, tame_rotation hσ⟩⟩

end Langlands.Ngo.Local
