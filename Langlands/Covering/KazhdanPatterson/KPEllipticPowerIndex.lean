import Langlands.Covering.KazhdanPatterson.KPTensorCharacterIndex
import Langlands.BaseChange.TwistedLocalDescent.DiscriminantWeight

/-! # Index of powers modulo the covering center on an elliptic torus -/

namespace Langlands.KazhdanPatterson

open private TensorCharacter.scalar_ker TensorCharacter.degree from
  Langlands.Covering.KazhdanPatterson.KPTensorCharacterIndex
private theorem scalar_class_trivial {Q : Type} [CommGroup Q] (r : ℕ) (c : ℤ) (x : Q)
    (hr : x ^ r = 1) (he : x ^ ((r : ℤ) - 1 + 2 * r * c) = 1) : x = 1 := by
  rw [show (r : ℤ) - 1 + 2 * r * c = r * (1 + 2 * c) - 1 by ring,
    zpow_sub_one, zpow_mul, zpow_natCast, hr, one_zpow, one_mul, inv_eq_one] at he
  exact he


variable {F : Type} [Field F] {n r : ℕ} [NeZero n]

/-- The extra scalar powers contribute exactly the index of the center-degree
powers in the base field. The norm on the torus detects the relevant scalar
classes. -/
theorem kpPowerScalarIndex {T : Type} [CommGroup T] (f : Fˣ →* T) (N : T →* Fˣ)
    (hN : ∀ a, N (f a) = a ^ r) {ζ : Fˣ} (hζ : IsPrimitiveRoot ζ n) (c : ℤ) :
    let P := (powMonoidHom (α := T) n).range
    let Z := (f.comp (powMonoidHom (scalarCenterExponent n r c))).range
    (powMonoidHom (α := Fˣ) (kpCenterDegree r n c)).range.index * (P ⊔ Z).index = P.index := by
  intro P Z
  let m := scalarCenterExponent n r c
  let j := f.comp (powMonoidHom m)
  let U := (powMonoidHom (α := Fˣ) n).range
  let q := QuotientGroup.mk' U
  have hk : P.comap j = (powMonoidHom (α := Fˣ) (kpCenterDegree r n c)).range := by
    ext x
    rw [← TensorCharacter.scalar_ker (NeZero.pos n) hζ r c x]
    change (∃ t : T, t ^ n = f (x ^ m)) ↔ q (x ^ m) = 1
    constructor
    · rintro ⟨t, ht⟩
      have hr : q (x ^ m) ^ r = 1 := by
        rw [← map_pow, ← hN, ← ht, map_pow]
        exact (QuotientGroup.eq_one_iff _).mpr ⟨N t, rfl⟩
      have he : q (x ^ m) ^ ((r : ℤ) - 1 + 2 * r * c) = 1 := by
        refine (map_zpow q (x ^ m) ((r : ℤ) - 1 + 2 * r * c)).symm.trans ?_
        apply (QuotientGroup.eq_one_iff _).mpr
        exact (exists_pow_eq_zpow_iff n (NeZero.pos n) hζ _ _).mpr ⟨x, rfl⟩
      exact scalar_class_trivial r c _ hr he
    · intro hx
      obtain ⟨u, hu⟩ := (QuotientGroup.eq_one_iff (x ^ m) (N := U)).mp hx
      exact ⟨f u, (map_pow f u n).symm.trans (congrArg f hu)⟩
  rw [← hk, Subgroup.index_comap, ← Subgroup.relIndex_sup_left j.range P]
  exact Subgroup.relIndex_mul_index le_sup_left

/-- For an elliptic torus modeled by the units of a degree `r` local field
extension, the index of the product of the power subgroup and the projected
covering center is the square of the elliptic character multiplier. -/
def KPEllipticPowerIndexStatement : Prop :=
  ∀ (F E : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (r n : ℕ) [NeZero n], Module.finrank F E = r → (primitiveRoots n F).Nonempty → ∀ c : ℤ,
    let P := (powMonoidHom (α := Eˣ) n).range
    let Z := ((Units.map (algebraMap F E).toMonoidHom).comp
      (powMonoidHom (scalarCenterExponent n r c))).range
    (P ⊔ Z).FiniteIndex ∧ 0 < kpCharacterLiftConstant F r n c ∧
      ((P ⊔ Z).index : ℝ) = ((n : ℝ) / kpCharacterLiftConstant F r n c) ^ 2

theorem kpEllipticPowerIndex : KPEllipticPowerIndexStatement := by
  intro F E _ _ _ _ _ _ _ _ _ _ _ _ r n _ hr hroot c P Z
  obtain ⟨ζ, hζ⟩ := hroot
  have hz := (mem_primitiveRoots (NeZero.pos n)).mp hζ
  have hu : IsPrimitiveRoot (Units.mk0 ζ (hz.ne_zero (NeZero.ne n))) n := IsPrimitiveRoot.coe_units_iff.mp hz
  let f := Units.map (algebraMap F E).toMonoidHom
  let N := Units.map (Algebra.norm F (S := E))
  have hN (a : Fˣ) : N (f a) = a ^ r := by
    apply Units.ext
    change Algebra.norm F (algebraMap F E a.val) = _
    rw [Algebra.norm_algebraMap, hr, Units.val_pow_eq_pow_val]
  have hnE : (n : E) ≠ 0 := by
    rw [← map_natCast (algebraMap F E) n]
    exact (map_ne_zero_iff (algebraMap F E) (algebraMap F E).injective).mpr (by exact_mod_cast NeZero.ne n)
  have hP : P.FiniteIndex := (kpLocalUnitPowerIndex E n hnE).2.1
  have hcard := (hz.map_of_injective (algebraMap F E).injective).card_rootsOfUnity
  let A := LocalField.residueNormalizedAbsoluteValue F
  have hn : 0 < A (n : F) := A.pos (by exact_mod_cast NeZero.ne n)
  have hidx : (P.index : ℝ) = (n : ℝ) * n / A (n : F) ^ r := by
    have he := (kpLocalUnitPowerIndex E n hnE).2.2.2
    rw [hcard, ← BaseChange.TwistedLocalDescent.residueNormalizedAbsoluteValue_norm (F := F),
      Algebra.norm_natCast, map_pow, hr] at he
    exact he
  obtain ⟨hd, hdeg⟩ := TensorCharacter.degree (n := n) (F := F) ⟨ζ, hζ⟩ r c
  have hi := congrArg (Nat.cast : ℕ → ℝ) (kpPowerScalarIndex f N hN hu c)
  rw [Nat.cast_mul, hdeg, hidx] at hi
  have hC : 0 < kpCharacterLiftConstant F r n c := mul_pos hd (Real.rpow_pos_of_pos hn _)
  refine ⟨Subgroup.finiteIndex_of_le le_sup_left, hC, ?_⟩
  rw [div_pow, eq_div_iff (pow_ne_zero 2 hC.ne'), kpCharacterLiftConstant, mul_pow,
    ← Real.rpow_mul_natCast hn.le, Nat.cast_ofNat, div_mul_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
    Real.rpow_natCast]
  rw [← mul_assoc, mul_comm _ (kpLocalDegreeFactor F (kpCenterDegree r n c) ^ 2), hi,
    div_mul_cancel₀ _ (pow_ne_zero _ hn.ne'), sq]

end Langlands.KazhdanPatterson
