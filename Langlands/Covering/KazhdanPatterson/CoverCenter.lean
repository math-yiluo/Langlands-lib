import Langlands.Covering.KazhdanPatterson.TorusRadical
import Langlands.Group.GL.Transvection

/-! # The scalar center of a determinant-twisted cover -/

namespace Langlands.CentralTwoCocycle

open NormalizedTwoCocycle.Extension (inl sectionMap inl_injective)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

variable {G A : Type*} [Group G] [CommGroup A]

/-- For commuting base points, the commutator of lifts is the ratio of the two cocycle values. -/
theorem commutator_of_commute (σ : CentralTwoCocycle G A) (x y : σ.Extension)
    (h : Commute x.right y.right) :
    ⁅x, y⁆ = inl σ (σ (x.right, y.right) / σ (y.right, x.right)) := by
  let k := σ (x.right, y.right) / σ (y.right, x.right)
  have hmul : x * y = inl σ k * (y * x) := by
    apply NormalizedTwoCocycle.Extension.ext
    · simp only [NormalizedTwoCocycle.Extension.mul_left,
        NormalizedTwoCocycle.Extension.inl_left, NormalizedTwoCocycle.Extension.inl_right,
        NormalizedTwoCocycle.one_left, mul_one]
      change x.left * y.left * σ (x.right, y.right) =
        k * (y.left * x.left * σ (y.right, x.right))
      calc
        _ = (k * σ (y.right, x.right)) * (y.left * x.left) := by
          rw [show k * σ (y.right, x.right) = σ (x.right, y.right) from div_mul_cancel _ _]
          ac_rfl
        _ = _ := by ac_rfl
    · simpa only [NormalizedTwoCocycle.Extension.mul_right,
        NormalizedTwoCocycle.Extension.inl_right, one_mul] using h.eq
  change ⁅x, y⁆ = inl σ k
  calc
    _ = (x * y) * (y * x)⁻¹ := by simp only [commutatorElement_def, mul_inv_rev, mul_assoc]
    _ = _ := by rw [hmul, mul_inv_cancel_right]

/-- Commutation with a lift of a central base point defines a character of the base group. -/
def centralCommutatorCharacter (σ : CentralTwoCocycle G A) (z : Subgroup.center G) : G →* A where
  toFun g := σ (z.val, g) / σ (g, z.val)
  map_one' := by simp
  map_mul' g h := by
    let x := sectionMap σ z.val
    let y := sectionMap σ g
    let w := sectionMap σ h
    have hc (t : σ.Extension) : Commute x.right t.right :=
      (Subgroup.mem_center_iff.mp z.property t.right).symm
    have he := commutatorElement_mul_right_eq_mul_conj x y w
    rw [commutator_of_commute σ x (y * w) (hc _),
      commutator_of_commute σ x y (hc _), commutator_of_commute σ x w (hc _)] at he
    let a := σ (z.val, g) / σ (g, z.val)
    let b := σ (z.val, h) / σ (h, z.val)
    change inl σ (σ (z.val, g * h) / σ (g * h, z.val)) =
      inl σ a * y * inl σ b * y⁻¹ at he
    have hy : y * inl σ b = inl σ b * y :=
      Subgroup.mem_center_iff.mp (inl_mem_center σ b) y
    rw [mul_assoc (inl σ a) y, hy, ← mul_assoc, mul_assoc (inl σ a * inl σ b),
      mul_inv_cancel, mul_one, ← map_mul] at he
    exact inl_injective σ he

@[simp]
theorem centralCommutatorCharacter_apply (σ : CentralTwoCocycle G A) (z : Subgroup.center G)
    (g : G) : σ.centralCommutatorCharacter z g = σ (z.val, g) / σ (g, z.val) := rfl

theorem right_mem_center (σ : CentralTwoCocycle G A) {x : σ.Extension}
    (hx : x ∈ Subgroup.center σ.Extension) : x.right ∈ Subgroup.center G := by
  apply Subgroup.mem_center_iff.mpr
  intro g
  exact congrArg NormalizedTwoCocycle.Extension.right
    (Subgroup.mem_center_iff.mp hx (sectionMap σ g))

theorem mem_center_iff_centralCommutatorCharacter (σ : CentralTwoCocycle G A) (x : σ.Extension)
    (hx : x.right ∈ Subgroup.center G) :
    x ∈ Subgroup.center σ.Extension ↔ ∀ g, σ.centralCommutatorCharacter ⟨x.right, hx⟩ g = 1 := by
  have hc (y : σ.Extension) : Commute x.right y.right :=
    (Subgroup.mem_center_iff.mp hx y.right).symm
  constructor
  · intro h g
    let y := sectionMap σ g
    have hxy := commutatorElement_eq_one_iff_mul_comm.mpr
      (Subgroup.mem_center_iff.mp h y).symm
    rw [commutator_of_commute σ x y (hc y), ← map_one (inl σ)] at hxy
    exact inl_injective σ hxy
  · intro h
    apply Subgroup.mem_center_iff.mpr
    intro y
    symm
    apply commutatorElement_eq_one_iff_mul_comm.mp
    rw [commutator_of_commute σ x y (hc y)]
    change inl σ (σ.centralCommutatorCharacter ⟨x.right, hx⟩ y.right) = 1
    rw [h, map_one]

end Langlands.CentralTwoCocycle

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarToCenter transvectionUnit)
open GeneralLinear.Iwasawa (diagonalUnits)
open scoped BigOperators

attribute [local instance] trivialCoefficientAction

variable {r : ℕ} {F A : Type*} [Field F] [CommGroup A]

private theorem transvectionUnit_pow (i j : Fin r) (hij : i ≠ j) (a : F) (e : ℕ) :
    (transvectionUnit i j hij a) ^ e = transvectionUnit i j hij ((e : F) * a) := by
  induction e with
  | zero =>
    apply Units.ext
    simp [transvectionUnit, Matrix.transvection]
  | succ e ih =>
    rw [pow_succ, ih]
    apply Units.ext
    change Matrix.transvection i j ((e : F) * a) * Matrix.transvection i j a =
      Matrix.transvection i j (((e + 1 : ℕ) : F) * a)
    rw [Matrix.transvection_mul_transvection_same _ _ hij, Nat.cast_succ, add_mul, one_mul]

/-- A character into an exponent-`e` group is determined by the diagonal torus
when `e` is nonzero in the field. -/
theorem character_eq_one_of_diagonal (χ : GeneralLinear r F →* A)
    (e : ℕ) (he : (e : F) ≠ 0) (hA : ∀ a : A, a ^ e = 1)
    (hdiag : ∀ t, χ (diagonalUnits t) = 1) (g : GeneralLinear r F) : χ g = 1 := by
  let P (M : Matrix (Fin r) (Fin r) F) := ∀ z : GeneralLinear r F, z.val = M → χ z = 1
  refine Matrix.diagonal_transvection_induction_of_det_ne_zero P g.val g.det_ne_zero
    ?_ ?_ ?_ g rfl
  · intro D hD z hz
    have hd : ∀ i, D i ≠ 0 := by
      simpa only [Matrix.det_diagonal, Finset.prod_ne_zero_iff, Finset.mem_univ,
        true_implies] using hD
    let t (i : Fin r) := Units.mk0 (D i) (hd i)
    have hzt : z = diagonalUnits t := Units.ext hz
    rw [hzt, hdiag]
  · intro t z hz
    have hzt : z = transvectionUnit t.i t.j t.hij t.c := Units.ext hz
    let x := transvectionUnit t.i t.j t.hij ((e : F)⁻¹ * t.c)
    have hx : x ^ e = z := by
      rw [hzt, transvectionUnit_pow]
      congr 1
      rw [← mul_assoc, mul_inv_cancel₀ he, one_mul]
    rw [← hx, map_pow, hA]
  · intro D E hD hE hPD hPE z hz
    let d := Matrix.GeneralLinearGroup.mkOfDetNeZero D hD
    let e' := Matrix.GeneralLinearGroup.mkOfDetNeZero E hE
    have hze : z = d * e' := Units.ext hz
    rw [hze, map_mul, hPD d rfl, hPE e' rfl, one_mul]

theorem diagonalUnits_const_eq_scalar (a : Fˣ) :
    diagonalUnits (fun _ : Fin r => a) = scalar a := by
  apply Units.ext
  change Matrix.diagonal (fun _ : Fin r => (a : F)) = Matrix.scalar (Fin r) (a : F)
  rfl

variable (σ : CentralTwoCocycle (GeneralLinear r F) A) (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)

include hσ

theorem scalarCommutatorCharacter_diagonal (a : Fˣ) (t : Fin r → Fˣ) :
    σ.centralCommutatorCharacter (scalarToCenter a) (diagonalUnits t) =
      torusCommutatorPairing H c (fun _ => a) t := by
  change σ (scalar a, diagonalUnits t) / σ (diagonalUnits t, scalar a) = _
  rw [← diagonalUnits_const_eq_scalar, hσ, hσ, torusCommutatorPairing_apply]

theorem scalarLift_mem_center_iff (e : ℕ) (he : (e : F) ≠ 0) (hA : ∀ a : A, a ^ e = 1)
    (x : σ.Extension) (a : Fˣ) (hx : x.right = scalar a) :
    x ∈ Subgroup.center σ.Extension ↔ (fun _ : Fin r => a) ∈ torusRadical H c := by
  have hz : x.right ∈ Subgroup.center (GeneralLinear r F) := by
    rw [hx]
    exact (scalarToCenter a).property
  have hz' : (⟨x.right, hz⟩ : Subgroup.center (GeneralLinear r F)) = scalarToCenter a :=
    Subtype.ext hx
  rw [σ.mem_center_iff_centralCommutatorCharacter x hz, hz', mem_torusRadical_iff]
  constructor
  · intro h t
    rw [← scalarCommutatorCharacter_diagonal σ H c hσ, h]
  · intro h g
    refine character_eq_one_of_diagonal _ e he hA ?_ g
    intro t
    rw [scalarCommutatorCharacter_diagonal σ H c hσ, h]

omit hσ in
private theorem constant_mem_torusRadical_iff (hr : 0 < r)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (a : Fˣ) :
    (fun _ : Fin r => a) ∈ torusRadical H c ↔ ∀ b, H (a ^ ((r : ℤ) - 1 + 2 * r * c)) b = 1 := by
  rw [mem_torusRadical_iff_coordinate H hskew]
  have hdet : diagonalDeterminant (fun _ : Fin r => a) = a ^ r := by simp
  simp only [hdet]
  have hpow : (a ^ r) ^ (2 * c + 1) / a = a ^ ((r : ℤ) - 1 + 2 * r * c) := by
    rw [← zpow_natCast, ← zpow_mul, div_eq_mul_inv, ← zpow_neg_one, ← zpow_add]
    congr 1
    ring
  rw [hpow]
  exact ⟨fun h => h ⟨0, hr⟩, fun h _ => h⟩

/-- The scalar-power criterion for the center of a cover with the Kazhdan–Patterson torus law. -/
theorem cover_mem_center_iff_scalar_power (hr : 0 < r)
    (hskew : ∀ a b, H b a = (H a b)⁻¹) (e : ℕ) (he : (e : F) ≠ 0)
    (hA : ∀ a : A, a ^ e = 1) (hrad : ∀ a, (∀ b, H a b = 1) ↔ ∃ u, u ^ e = a)
    (x : σ.Extension) :
    x ∈ Subgroup.center σ.Extension ↔
      ∃ a : Fˣ, x.right = scalar a ∧ ∃ u : Fˣ, u ^ e = a ^ ((r : ℤ) - 1 + 2 * r * c) := by
  constructor
  · intro hx
    have hz := σ.right_mem_center hx
    rw [Matrix.GeneralLinearGroup.center_eq_range_scalar] at hz
    obtain ⟨a, ha⟩ := hz
    refine ⟨a, ha.symm, (hrad _).mp ?_⟩
    exact (constant_mem_torusRadical_iff H c hr hskew a).mp
      ((scalarLift_mem_center_iff σ H c hσ e he hA x a ha.symm).mp hx)
  · rintro ⟨a, ha, hu⟩
    exact (scalarLift_mem_center_iff σ H c hσ e he hA x a ha).mpr
      ((constant_mem_torusRadical_iff H c hr hskew a).mpr ((hrad _).mpr hu))

end Langlands.KazhdanPatterson
