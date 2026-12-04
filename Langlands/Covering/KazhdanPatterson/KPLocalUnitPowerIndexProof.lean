import Langlands.Covering.KazhdanPatterson.KPLocalUnitPowerIndexStatement
import Langlands.ClassFieldTheory.Global.LocalPowerIndex
import Langlands.LocalField.UnitFiltrationIndex
import Langlands.LocalField.UniformizerUnitDecompositionProof
import Mathlib.Data.ZMod.QuotientGroup

/-!
# Exact indices of local unit powers

This module proves `KPLocalUnitPowerIndexStatement` (Kazhdan–Patterson, *Metaplectic forms*,
Lemma 0.3.2). With `k` the normalized order of `n` and `ϖ` a uniformizer, the `n`-th power map
carries `A = 1 + nϖ𝒪` onto `B = 1 + n²ϖ𝒪` and is injective on `A`. Hence the index of the
`n`-th powers in `𝒪ˣ` is `[A : B]` times the number of `n`-th roots of unity, and
`[A : B] = q^k = |n|⁻¹` by the index formula for the unit filtration. The factor `n` for `Fˣ`
comes from the decomposition `Fˣ ≅ 𝒪ˣ × ℤ` by the uniformizer.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open ValuativeRel IsLocalRing
open Langlands.ClassFieldTheory.Global (exists_one_add_mul_mul_pow_eq one_add_mul_mul_pow_eq)
open Langlands.GaloisCohomology.Local (integerUnitsMap integerUnitsMap_injective
  integerUnitOfValuationEqOne valuation_integerUnitsMap integerCongruenceUnits
  integerCongruenceUnits_finiteIndex mem_integerCongruenceUnits_iff isAdicComplete_integer)

universe u

/-- If an endomorphism of a commutative group maps `A` onto a finite-index subgroup `B ≤ A`
and is injective on `A`, the index of its image is `[A : B]` times the order of its kernel. -/
private theorem index_of_map_with_trivial_kernel {G : Type*} [CommGroup G]
    (f : G →* G) (A B : Subgroup G) [B.FiniteIndex]
    (hmap : A.map f = B) (hBA : B ≤ A) (hker : A ⊓ f.ker = ⊥) :
    f.range.index = B.relIndex A * Nat.card f.ker := by
  have hB : B.index = (A ⊔ f.ker).index * f.range.index := by
    rw [← hmap, Subgroup.index_map]
  have hA := Subgroup.relIndex_mul_index (H := A) (K := A ⊔ f.ker) le_sup_left
  have hcard : A.relIndex f.ker = Nat.card f.ker := by
    have h := Subgroup.relIndex_mul_card A f.ker
    simpa [hker] using h
  have hne : (A ⊔ f.ker).index ≠ 0 := by
    intro h
    rw [h, zero_mul] at hB
    exact Subgroup.FiniteIndex.index_ne_zero hB
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hne)
  calc
    (A ⊔ f.ker).index * f.range.index = B.index := hB.symm
    _ = B.relIndex A * A.index := (Subgroup.relIndex_mul_index hBA).symm
    _ = (A ⊔ f.ker).index * (B.relIndex A * Nat.card f.ker) := by
      rw [← hA, Subgroup.relIndex_sup_left, hcard]
      ring

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For `c ∈ 𝓂`, the `n`-th power map carries `1 + n c 𝒪` onto `1 + n² c 𝒪`: the binomial
expansion gives the inclusion and Hensel's lemma the surjectivity. -/
private theorem map_congruence_pow (n : ℕ) (hn : n ≠ 0) (c : 𝒪[F]) (hc : c ∈ 𝓂[F]) :
    (integerCongruenceUnits F (Ideal.span {(n : 𝒪[F]) * c})).map (powMonoidHom n) =
      integerCongruenceUnits F (Ideal.span {(n : 𝒪[F]) ^ 2 * c}) := by
  have := isAdicComplete_integer F
  ext w
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ((mem_integerCongruenceUnits_iff _ _).mp hx)
    obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
    have hx' : (x : 𝒪[F]) = 1 + ((e + 1 : ℕ) : 𝒪[F]) * c * z := by
      rw [← sub_eq_iff_eq_add', ← hz]
      ring
    rw [mem_integerCongruenceUnits_iff, powMonoidHom_apply, Units.val_pow_eq_pow_val,
      hx', one_add_mul_mul_pow_eq e c z, add_sub_cancel_left]
    exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
  · intro hw
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton'.mp ((mem_integerCongruenceUnits_iff _ _).mp hw)
    obtain ⟨z, hz⟩ := exists_one_add_mul_mul_pow_eq 𝓂[F] n hn c hc t
    have hzy : (1 + (n : 𝒪[F]) * c * z) ^ n = w := by
      rw [hz]
      linear_combination ht
    have hu : IsUnit (1 + (n : 𝒪[F]) * c * z) :=
      (isUnit_pow_iff hn).mp (hzy ▸ w.isUnit)
    refine ⟨hu.unit, (mem_integerCongruenceUnits_iff _ _).mpr ?_, ?_⟩
    · rw [IsUnit.unit_spec, add_sub_cancel_left]
      exact Ideal.mem_span_singleton'.mpr ⟨z, by ring⟩
    · apply Units.ext
      rw [powMonoidHom_apply, Units.val_pow_eq_pow_val, IsUnit.unit_spec, hzy]

/-- For `c ∈ 𝓂` nonzero and `n` nonzero in `𝒪`, no `n`-th root of unity other than `1` lies
in `1 + n c 𝒪`. -/
private theorem congruence_inf_pow_kernel (n : ℕ) (hn : (n : 𝒪[F]) ≠ 0)
    (c : 𝒪[F]) (hc : c ∈ 𝓂[F]) (hc₀ : c ≠ 0) :
    integerCongruenceUnits F (Ideal.span {(n : 𝒪[F]) * c}) ⊓ (powMonoidHom n).ker = ⊥ := by
  apply le_antisymm ?_ bot_le
  intro x hx
  obtain ⟨z, hz⟩ := Ideal.mem_span_singleton'.mp ((mem_integerCongruenceUnits_iff _ _).mp hx.1)
  have hxpow : (x : 𝒪[F]) ^ n = 1 := congrArg Units.val (MonoidHom.mem_ker.mp hx.2)
  have hn₀ : n ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨e, rfl⟩ : ∃ e, n = e + 1 := ⟨n - 1, by omega⟩
  have hx' : (x : 𝒪[F]) = 1 + ((e + 1 : ℕ) : 𝒪[F]) * c * z := by
    rw [← sub_eq_iff_eq_add', ← hz]
    ring
  rw [hx', one_add_mul_mul_pow_eq e c z, add_eq_left] at hxpow
  let S := ∑ k ∈ Finset.range e, (((e + 1).choose (k + 2) : ℕ) : 𝒪[F]) *
    ((e + 1 : ℕ) : 𝒪[F]) ^ k * c ^ k * z ^ k
  have hzsum : z + c * (z ^ 2 * S) = 0 :=
    (mul_eq_zero.mp hxpow).resolve_left (mul_ne_zero (pow_ne_zero 2 hn) hc₀)
  have hfactor : z * (1 + c * z * S) = 0 := by
    linear_combination hzsum
  have hne : 1 + c * z * S ≠ 0 := by
    intro he
    have hmem : c * z * S ∈ 𝓂[F] := Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ hc)
    have hone : (1 : 𝒪[F]) ∈ 𝓂[F] := by
      rw [eq_neg_of_add_eq_zero_left he]
      exact (𝓂[F]).neg_mem hmem
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hone
    exact hone isUnit_one
  have hz₀ : z = 0 := (mul_eq_zero.mp hfactor).resolve_right hne
  apply Subgroup.mem_bot.mpr
  apply Units.ext
  simp [hx', hz₀]

/-- Membership in a principal ideal of `𝒪` is a lower bound on the normalized order. -/
private theorem mem_span_iff_order (b x : 𝒪[F]) (k : ℕ)
    (hb : FML.ord F (b : F) = ((k : ℤ) : WithTop ℤ)) :
    x ∈ Ideal.span {b} ↔ ((k : ℤ) : WithTop ℤ) ≤ FML.ord F (x : F) := by
  rw [Ideal.mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩
    rw [Subring.coe_mul, FML.ord_mul, hb]
    have hy := (FML.ord_nonneg_iff_mem_integer F (y : F)).mpr y.property
    exact le_add_of_nonneg_right hy
  · intro hx
    have hb₀ : (b : F) ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [hb]; simp)
    let y := (x : F) / (b : F)
    have hy : y ∈ 𝒪[F] := by
      rw [← FML.ord_nonneg_iff_mem_integer]
      change 0 ≤ FML.ord F ((x : F) / (b : F))
      rw [div_eq_mul_inv, FML.ord_mul, AddValuation.map_inv, hb]
      by_cases ht : FML.ord F (x : F) = ⊤
      · rw [ht, WithTop.top_add]
        exact le_top
      · obtain ⟨m, hm⟩ := WithTop.ne_top_iff_exists.mp ht
        rw [← hm] at hx ⊢
        rw [← WithTop.LinearOrderedAddCommGroup.coe_neg, ← WithTop.coe_add, ← WithTop.coe_zero,
          WithTop.coe_le_coe]
        have := WithTop.coe_le_coe.mp hx
        omega
    refine ⟨⟨y, hy⟩, Subtype.ext ?_⟩
    change (x : F) = (b : F) * ((x : F) / (b : F))
    field_simp

/-- The congruence units modulo an element of order `k ≥ 1` are the `k`-th layer of the unit
filtration. -/
private theorem map_congruence_eq_filtration (b : 𝒪[F]) (k : ℕ) (hk : 0 < k)
    (hb : FML.ord F (b : F) = ((k : ℤ) : WithTop ℤ)) :
    (integerCongruenceUnits F (Ideal.span {b})).map (integerUnitsMap F) = FML.unitFiltration F k := by
  ext x
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [FML.mem_unitFiltration_iff_of_pos F hk]
    exact (mem_span_iff_order b ((w : 𝒪[F]) - 1) k hb).mp
      ((mem_integerCongruenceUnits_iff _ _).mp hw)
  · intro hx
    have hxu : x ∈ FML.unitGroup F := by
      obtain ⟨j, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hk.ne'
      exact ((FML.mem_unitFiltration_succ F j x).mp hx).1
    let w := integerUnitOfValuationEqOne x ((Valuation.mem_unitGroup_iff F (valuation F) x).mp hxu)
    refine ⟨w, ?_, Units.ext rfl⟩
    exact (mem_integerCongruenceUnits_iff _ _).mpr
      ((mem_span_iff_order b ((w : 𝒪[F]) - 1) k hb).mpr
        ((FML.mem_unitFiltration_iff_of_pos F hk x).mp hx))

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- The kernel of the `n`-th power map on `𝒪ˣ` has as many elements as `μₙ(F)`: every root of
unity in `F` has valuation one. -/
private theorem card_integral_pow_kernel (n : ℕ) (hn : n ≠ 0) :
    Nat.card (powMonoidHom n : 𝒪[F]ˣ →* 𝒪[F]ˣ).ker = Nat.card (rootsOfUnity n F) := by
  let f (x : (powMonoidHom n : 𝒪[F]ˣ →* 𝒪[F]ˣ).ker) : rootsOfUnity n F :=
    ⟨integerUnitsMap F x.val, (mem_rootsOfUnity n _).mpr (by
      rw [← map_pow]
      exact congrArg (integerUnitsMap F) (MonoidHom.mem_ker.mp x.property) |>.trans (map_one _) )⟩
  refine Nat.card_congr (Equiv.ofBijective f ⟨?_, ?_⟩)
  · intro x y he
    exact Subtype.ext (integerUnitsMap_injective (congrArg Subtype.val he))
  · intro y
    have hy := (mem_rootsOfUnity n (y : Fˣ)).mp y.property
    have hval : valuation F ((y : Fˣ) : F) = 1 := by
      apply (pow_eq_one_iff_of_nonneg zero_le hn).mp
      rw [← map_pow, ← Units.val_pow_eq_pow_val, hy, Units.val_one, map_one]
    let w := integerUnitOfValuationEqOne (y : Fˣ) hval
    have hw : integerUnitsMap F w = (y : Fˣ) := Units.ext rfl
    have hker : w ∈ (powMonoidHom n : 𝒪[F]ˣ →* 𝒪[F]ˣ).ker := by
      apply MonoidHom.mem_ker.mpr
      apply integerUnitsMap_injective (K := F)
      change integerUnitsMap F (w ^ n) = integerUnitsMap F 1
      rw [map_pow, hw, hy, map_one]
    exact ⟨⟨w, hker⟩, Subtype.ext hw⟩

/-- The units of `𝒪` are the units of `F` of valuation one. -/
private def integralUnitEquiv : 𝒪[F]ˣ ≃* FML.unitGroup F := by
  let f := (integerUnitsMap F).codRestrict (FML.unitGroup F)
    (fun w => (Valuation.mem_unitGroup_iff F (valuation F) _).mpr (valuation_integerUnitsMap w))
  refine MulEquiv.ofBijective f ⟨?_, ?_⟩
  · intro x y he
    exact integerUnitsMap_injective (congrArg Subtype.val he)
  · intro w
    let b := integerUnitOfValuationEqOne (w : Fˣ) ((Valuation.mem_unitGroup_iff F (valuation F) _).mp w.property)
    exact ⟨b, Subtype.ext (Units.ext rfl)⟩

/-- The uniformizer as a field unit. -/
private def uniformizerUnit : Fˣ :=
  Units.mk0 (LocalField.uniformizer F) (LocalField.uniformizer_ne_zero F)

/-- The homomorphism `(u, m) ↦ u ϖ^m` on integral units times the integers. -/
private def unitProductHom : FML.unitGroup F × Multiplicative ℤ →* Fˣ where
  toFun x := (x.1 : Fˣ) * uniformizerUnit ^ x.2.toAdd
  map_one' := by simp
  map_mul' x y := by
    simp only [Prod.fst_mul, Prod.snd_mul, Subgroup.coe_mul, toAdd_mul, zpow_add]
    exact mul_mul_mul_comm _ _ _ _

private theorem unitProductHom_bijective : Function.Bijective (unitProductHom (F := F)) :=
  (LocalField.uniformizerUnitDecomposition F uniformizerUnit (LocalField.ord_uniformizer F)).comp
    ((Equiv.refl (FML.unitGroup F)).prodCongr Multiplicative.toAdd).bijective

/-- The decomposition `Fˣ ≅ 𝒪ˣ × ℤ` by the uniformizer. -/
private def unitProductEquiv : (𝒪[F]ˣ × Multiplicative ℤ) ≃* Fˣ :=
  (integralUnitEquiv.prodCongr (MulEquiv.refl _)).trans
    (MulEquiv.ofBijective unitProductHom unitProductHom_bijective)

/-- The `n`-th powers in the infinite cyclic group have index `n`. -/
private theorem index_integer_powers (n : ℕ) :
    (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range.index = n := by
  have he : (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range =
      (AddSubgroup.zmultiples (n : ℤ)).toSubgroup := by
    ext x
    change (∃ y : Multiplicative ℤ, y ^ n = x) ↔ x.toAdd ∈ AddSubgroup.zmultiples (n : ℤ)
    rw [Int.mem_zmultiples_iff]
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.toAdd, by rw [toAdd_pow, nsmul_eq_mul]⟩
    · rintro ⟨k, hk⟩
      refine ⟨Multiplicative.ofAdd k, Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_pow, toAdd_ofAdd, hk, nsmul_eq_mul]
  rw [he, AddSubgroup.index_toSubgroup, Int.index_zmultiples]
  simp

/-- The index of the `n`-th powers in `Fˣ` is `n` times their index in `𝒪ˣ`. -/
private theorem index_field_powers (n : ℕ) :
    (powMonoidHom n : Fˣ →* Fˣ).range.index =
      n * (powMonoidHom n : 𝒪[F]ˣ →* 𝒪[F]ˣ).range.index := by
  let e := unitProductEquiv (F := F)
  let A := (powMonoidHom n : 𝒪[F]ˣ →* 𝒪[F]ˣ).range
  let B := (powMonoidHom n : Multiplicative ℤ →* Multiplicative ℤ).range
  have he : (A.prod B).map (e : 𝒪[F]ˣ × Multiplicative ℤ →* Fˣ) =
      (powMonoidHom n : Fˣ →* Fˣ).range := by
    ext x
    constructor
    · rintro ⟨⟨_, _⟩, ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, rfl⟩
      exact ⟨e (u, v), (map_pow e (u, v) n).symm⟩
    · rintro ⟨x, rfl⟩
      obtain ⟨⟨u, v⟩, rfl⟩ := e.surjective x
      exact ⟨(u ^ n, v ^ n), ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩, map_pow e (u, v) n⟩
  rw [← he, Subgroup.index_map_equiv, Subgroup.index_prod, index_integer_powers, mul_comm]

/-- Kazhdan–Patterson, *Metaplectic forms*, Lemma 0.3.2, p. 56: for `n` nonzero in `F`,
`[𝒪ˣ : 𝒪ˣⁿ] = #μₙ(F) / |n|` and `[Fˣ : Fˣⁿ] = n · #μₙ(F) / |n|`. -/
theorem kpLocalUnitPowerIndex : KPLocalUnitPowerIndexStatement.{u} := by
  intro F _ _ _ _ n hn
  have hn₀ : n ≠ 0 := by rintro rfl; simp at hn
  let O := FML.ringOfIntegers F
  let f : Oˣ →* Oˣ := powMonoidHom n
  have hnO : (n : O) ≠ 0 := by
    intro h
    exact hn (by simpa using congrArg Subtype.val h)
  obtain ⟨j, hj⟩ := WithTop.ne_top_iff_exists.mp ((FML.ord_ne_top_iff F).mpr hn)
  have hnonneg : 0 ≤ j := by
    have hm : (n : F) ∈ O := by simp
    have h := (FML.ord_nonneg_iff_mem_integer F (n : F)).mpr hm
    rw [← hj] at h
    exact WithTop.coe_le_coe.mp h
  let k := j.toNat
  have hk : FML.ord F (n : F) = ((k : ℤ) : WithTop ℤ) := by
    change FML.ord F (n : F) = ((j.toNat : ℤ) : WithTop ℤ)
    rw [Int.toNat_of_nonneg hnonneg]
    exact hj.symm
  let c : O := ⟨LocalField.uniformizer F, (FML.ord_nonneg_iff_mem_integer F _).mp (by simp)⟩
  have hc : c ∈ 𝓂[F] := (FML.mem_maximalIdeal_iff_ord_pos F c).mpr (by simp [c])
  have hc₀ : c ≠ 0 := fun h => LocalField.uniformizer_ne_zero F (congrArg Subtype.val h)
  let I : Ideal O := Ideal.span {(n : O) * c}
  let J : Ideal O := Ideal.span {(n : O) ^ 2 * c}
  let A := integerCongruenceUnits F I
  let B := integerCongruenceUnits F J
  have hAmap : A.map (integerUnitsMap F) = FML.unitFiltration F (k + 1) := by
    apply map_congruence_eq_filtration _ _ (by omega)
    change FML.ord F ((n : F) * LocalField.uniformizer F) = _
    rw [FML.ord_mul, hk, LocalField.ord_uniformizer]
    norm_cast
  have hBmap : B.map (integerUnitsMap F) = FML.unitFiltration F (2 * k + 1) := by
    apply map_congruence_eq_filtration _ _ (by omega)
    change FML.ord F ((n : F) ^ 2 * LocalField.uniformizer F) = _
    rw [FML.ord_mul, (FML.ord F).map_pow, hk, LocalField.ord_uniformizer, ← WithTop.coe_nsmul,
      ← WithTop.coe_one, ← WithTop.coe_add, WithTop.coe_inj]
    push_cast
    ring
  have hBA : B ≤ A := by
    rw [← Subgroup.map_le_map_iff_of_injective (integerUnitsMap_injective (K := F)), hAmap, hBmap]
    exact FML.unitFiltration_le_of_le F (by omega) (by omega)
  have hrel : B.relIndex A = LocalField.residueCardinality F ^ k := by
    rw [← Subgroup.relIndex_map_map_of_injective B A (integerUnitsMap_injective (K := F)), hAmap, hBmap,
      FML.relIndex_unitFiltration F (by omega) (by omega), show 2 * k + 1 - (k + 1) = k by omega]
    rfl
  have : B.FiniteIndex := integerCongruenceUnits_finiteIndex (by
    show Ideal.span {(n : O) ^ 2 * c} ≠ ⊥
    rw [Ne, Ideal.span_singleton_eq_bot]
    exact mul_ne_zero (pow_ne_zero 2 hnO) hc₀)
  have hpow : A.map f = B := map_congruence_pow n hn₀ c hc
  have hindex : f.range.index = LocalField.residueCardinality F ^ k * Nat.card (rootsOfUnity n F) := by
    rw [index_of_map_with_trivial_kernel f A B hpow hBA (congruence_inf_pow_kernel n hnO c hc hc₀),
      hrel, card_integral_pow_kernel n hn₀]
  have hUF : f.range.FiniteIndex := Subgroup.finiteIndex_of_le (hpow ▸ A.map_le_range f)
  have hPF := Langlands.GaloisCohomology.Local.finiteIndex_range_powMonoidHom hn
  have hreal : (f.range.index : ℝ) = Nat.card (rootsOfUnity n F) /
      LocalField.residueNormalizedAbsoluteValue F (n : F) := by
    rw [hindex, LocalField.residueNormalizedAbsoluteValue_of_ord_eq F hk, zpow_neg, zpow_natCast,
      Nat.cast_mul, Nat.cast_pow, div_inv_eq_mul, mul_comm]
  refine ⟨hUF, hPF, hreal, ?_⟩
  rw [index_field_powers, Nat.cast_mul, hreal, mul_div_assoc]

end Langlands.KazhdanPatterson
