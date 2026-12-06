import Langlands.Group.GL.UpperUnipotentNilpotent

/-! # Unit exponents on the upper unitriangular group over a ring -/

namespace Langlands.GeneralLinear

open UpperUnipotentFactorization (AgreeBelow StrictUpper agreeBelow_mul eq_of_agreeBelow
  mul_apply_eq_zero)

universe u

variable {n : ℕ} {R : Type u} [CommRing R]

local notation "Mat" => Matrix (Fin n) (Fin n) R

/-- The upper unitriangular matrix with strict part `X`. -/
def upperUnipotentOfStrict (X : Mat) (hX : StrictUpper X) : upperUnipotent n R := by
  have ht : (1 + X).IsUpperTriangular := by
    intro i j hji
    change j < i at hji
    rw [Matrix.add_apply, Matrix.one_apply_ne hji.ne', hX _ _ (not_lt_of_gt hji), add_zero]
  have hd (i : Fin n) : (1 + X) i i = 1 := by
    simp [hX i i (lt_irrefl i)]
  have hdet : (1 + X).det = 1 := by
    rw [Matrix.det_of_isUpperTriangular ht]
    simp [hd]
  exact ⟨Matrix.SpecialLinearGroup.toGL ⟨1 + X, hdet⟩, ht, hd⟩

@[simp] theorem upperUnipotentOfStrict_val (X : Mat) (hX : StrictUpper X) :
    (upperUnipotentOfStrict X hX).val.val = 1 + X := rfl

/-- Subtracting the identity from an upper unitriangular matrix gives a strict upper part. -/
theorem strictUpper_val_sub_one (g : upperUnipotent n R) : StrictUpper (g.val.val - 1) := by
  intro i j hij
  rcases eq_or_lt_of_le (not_lt.mp hij) with rfl | hji
  · simp
  · simp [g.property.1 hji, Matrix.one_apply_ne hji.ne']

section Topology

variable [TopologicalSpace R] [IsTopologicalRing R]

theorem continuous_upperUnipotentOfStrict {T : Type*} [TopologicalSpace T] {X : T → Mat}
    (hX : Continuous X) (h : ∀ t, StrictUpper (X t)) :
    Continuous (fun t => upperUnipotentOfStrict (X t) (h t)) :=
  Continuous.subtype_mk (Matrix.SpecialLinearGroup.continuous_toGL.comp
    (Continuous.subtype_mk (continuous_const.add hX) _)) _

end Topology

private def powerError (e : ℕ) (X : Mat) : Mat := (1 + X) ^ e - 1 - (e : R) • X

private theorem one_add_pow_eq (e : ℕ) (X : Mat) :
    (1 + X) ^ e = 1 + ((e : R) • X + powerError e X) := by
  unfold powerError
  abel

private theorem powerError_succ (e : ℕ) (X : Mat) :
    powerError (e + 1) X = powerError e X + ((e : R) • X + powerError e X) * X := by
  change (1 + X) ^ (e + 1) - 1 - ((e + 1 : ℕ) : R) • X = _
  rw [pow_succ, one_add_pow_eq e X, Nat.cast_succ, add_smul, one_smul]
  noncomm_ring

private theorem strictUpper_powerError (e : ℕ) {X : Mat} (hX : StrictUpper X) :
    StrictUpper (powerError e X) := by
  induction e with
  | zero => simp [powerError, StrictUpper]
  | succ e ih =>
    have hsum : StrictUpper ((e : R) • X + powerError e X) := by
      intro i j hij
      simp [hX i j hij, ih i j hij]
    intro i j hij
    simp only [powerError_succ, Matrix.add_apply, ih i j hij, mul_apply_eq_zero hsum hX hij,
      add_zero]

private theorem agreeBelow_powerError (e : ℕ) {X Y : Mat} {k : ℕ}
    (hX : StrictUpper X) (hY : StrictUpper Y) (h : AgreeBelow k X Y) :
    AgreeBelow (k + 1) (powerError e X) (powerError e Y) := by
  induction e with
  | zero => simp [powerError, AgreeBelow]
  | succ e ih =>
    have hs (Z : Mat) (hZ : StrictUpper Z) : StrictUpper ((e : R) • Z + powerError e Z) := by
      intro i j hij
      simp [hZ i j hij, strictUpper_powerError e hZ i j hij]
    have ht : AgreeBelow k ((e : R) • X + powerError e X) ((e : R) • Y + powerError e Y) := by
      intro i j hij
      simp only [Matrix.add_apply, Matrix.smul_apply, h i j hij, ih i j (by omega)]
    intro i j hij
    simp only [powerError_succ, Matrix.add_apply, ih i j hij,
      agreeBelow_mul (hs X hX) hX (hs Y hY) hY ht h i j hij]

private def powerRootStep (e : ℕ) (d : R) (Z X : Mat) : Mat := d • (Z - powerError e X)

private theorem strictUpper_powerRootStep (e : ℕ) (d : R) {Z X : Mat}
    (hZ : StrictUpper Z) (hX : StrictUpper X) : StrictUpper (powerRootStep e d Z X) := by
  intro i j hij
  simp [powerRootStep, hZ i j hij, strictUpper_powerError e hX i j hij]

private theorem strictUpper_iterate_powerRootStep (e : ℕ) (d : R) {Z X : Mat}
    (hZ : StrictUpper Z) (hX : StrictUpper X) (k : ℕ) :
    StrictUpper ((powerRootStep e d Z)^[k] X) := by
  induction k with
  | zero => exact hX
  | succ _ ih =>
    rw [Function.iterate_succ_apply']
    exact strictUpper_powerRootStep e d hZ ih

private theorem agreeBelow_iterate_powerRootStep (e : ℕ) (d : R) {Z X Y : Mat}
    (hZ : StrictUpper Z) (hX : StrictUpper X) (hY : StrictUpper Y) (k : ℕ) :
    AgreeBelow k ((powerRootStep e d Z)^[k] X) ((powerRootStep e d Z)^[k] Y) := by
  induction k with
  | zero =>
    intro i j h
    have hji : ¬ i < j := by
      change ¬ i.val < j.val
      omega
    exact (hX i j hji).trans (hY i j hji).symm
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    intro i j hij
    simp only [powerRootStep, Matrix.smul_apply, Matrix.sub_apply,
      agreeBelow_powerError e (strictUpper_iterate_powerRootStep e d hZ hX k)
        (strictUpper_iterate_powerRootStep e d hZ hY k) ih i j hij]

private theorem strictPart_powerRootStep_fixed (e : ℕ) (d : R) (hd : d * (e : R) = 1)
    (g : upperUnipotent n R) :
    powerRootStep e d ((g ^ e).val.val - 1) (g.val.val - 1) = g.val.val - 1 := by
  have h := one_add_pow_eq e (g.val.val - 1)
  rw [show (1 : Mat) + (g.val.val - 1) = g.val.val by abel] at h
  simp only [powerRootStep, Subgroup.coe_pow, Units.val_pow_eq_pow_val, h,
    add_sub_cancel_left, add_sub_cancel_right, smul_smul, hd, one_smul]

private def powerRoot (e : ℕ) (d : R) (a : upperUnipotent n R) : upperUnipotent n R :=
  upperUnipotentOfStrict ((powerRootStep e d (a.val.val - 1))^[n] 0)
    (strictUpper_iterate_powerRootStep e d (strictUpper_val_sub_one a) (fun _ _ _ => rfl) n)

private theorem powerRoot_pow (e : ℕ) (d : R) (hd : d * (e : R) = 1)
    (a : upperUnipotent n R) : powerRoot e d a ^ e = a := by
  let Z := a.val.val - 1
  let X := (powerRootStep e d Z)^[n] 0
  have hZ : StrictUpper Z := strictUpper_val_sub_one a
  have h0 : StrictUpper (0 : Mat) := fun _ _ _ => rfl
  have hfix : powerRootStep e d Z X = X := by
    change powerRootStep e d Z ((powerRootStep e d Z)^[n] 0) = _
    rw [← Function.iterate_succ_apply' (powerRootStep e d Z) n 0,
      Function.iterate_succ_apply]
    exact eq_of_agreeBelow (agreeBelow_iterate_powerRootStep e d hZ
      (strictUpper_powerRootStep e d hZ h0) h0 n)
  have hlinear : (e : R) • X = Z - powerError e X := by
    calc
      (e : R) • X = (e : R) • powerRootStep e d Z X := congrArg _ hfix.symm
      _ = Z - powerError e X := by
        rw [powerRootStep, smul_smul, mul_comm (e : R) d, hd, one_smul]
  apply Subtype.ext
  apply Units.ext
  change (1 + X) ^ e = a.val.val
  rw [one_add_pow_eq, hlinear, sub_add_cancel]
  change (1 : Mat) + (a.val.val - 1) = a.val.val
  abel

private theorem powerRoot_of_pow (e : ℕ) (d : R) (hd : d * (e : R) = 1)
    (a : upperUnipotent n R) : powerRoot e d (a ^ e) = a := by
  let Z := (a ^ e).val.val - 1
  have hfix : powerRootStep e d Z (a.val.val - 1) = a.val.val - 1 :=
    strictPart_powerRootStep_fixed e d hd a
  have h : (powerRootStep e d Z)^[n] 0 = (powerRootStep e d Z)^[n] (a.val.val - 1) :=
    eq_of_agreeBelow (agreeBelow_iterate_powerRootStep e d (strictUpper_val_sub_one (a ^ e))
      (fun _ _ _ => rfl) (strictUpper_val_sub_one a) n)
  rw [Function.iterate_fixed hfix n] at h
  apply Subtype.ext
  apply Units.ext
  change (1 : Mat) + (powerRootStep e d Z)^[n] 0 = a.val.val
  rw [h]
  abel

private theorem continuous_powerRoot [TopologicalSpace R] [IsTopologicalRing R]
    (e : ℕ) (d : R) : Continuous (powerRoot (n := n) e d) := by
  have hZ : Continuous (fun a : upperUnipotent n R => a.val.val - 1) :=
    (Units.continuous_val.comp continuous_subtype_val).sub continuous_const
  have hiter (k : ℕ) : Continuous
      (fun a : upperUnipotent n R => (powerRootStep e d (a.val.val - 1))^[k] 0) := by
    induction k with
    | zero => exact continuous_const
    | succ k ih =>
      have herror : Continuous (powerError e : Mat → Mat) := by
        unfold powerError
        fun_prop
      simp only [Function.iterate_succ_apply', powerRootStep]
      exact (hZ.sub (herror.comp ih)).const_smul d
  exact continuous_upperUnipotentOfStrict (hiter n) _

/-- Taking the `e`-th power is a homeomorphism of the upper unitriangular group when `(e : R)`
is a unit. Its inverse is obtained by successive corrections of the strict upper entries. -/
noncomputable def upperUnipotentUnitPowerHomeomorph [TopologicalSpace R] [IsTopologicalRing R]
    (e : ℕ) (he : IsUnit (e : R)) : upperUnipotent n R ≃ₜ upperUnipotent n R := by
  let d : R := ↑he.unit⁻¹
  have hd : d * (e : R) = 1 := by
    rw [← he.unit_spec]
    exact he.unit.inv_mul
  exact
    { toFun := fun a => a ^ e
      invFun := powerRoot e d
      left_inv := powerRoot_of_pow e d hd
      right_inv := powerRoot_pow e d hd
      continuous_toFun := continuous_pow e
      continuous_invFun := continuous_powerRoot e d }

@[simp] theorem upperUnipotentUnitPowerHomeomorph_apply [TopologicalSpace R] [IsTopologicalRing R]
    (e : ℕ) (he : IsUnit (e : R)) (a : upperUnipotent n R) :
    upperUnipotentUnitPowerHomeomorph e he a = a ^ e := rfl

end Langlands.GeneralLinear
