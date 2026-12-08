import Langlands.LocalField.ResidueNormalization
import Nyll.ClassFieldTheory.LocalClassFieldTheory.Finite.LocalReciprocity.SemilinearNaturality

/-! # Valuations along homeomorphic ring isomorphisms of local fields

A ring isomorphism `e : F ≃+* F'` of nonarchimedean local fields that is a homeomorphism
preserves the valuation order, the normalized valuation, the residue cardinality and the
residue-normalized absolute value.
-/

noncomputable section

open Filter Topology ValuativeRel
open scoped WithZero

namespace Langlands.LocalField

universe u v

section Single

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- An element has valuation less than one exactly when its powers tend to zero. -/
theorem valuation_lt_one_iff_tendsto_pow (x : F) :
    valuation F x < 1 ↔ Tendsto (fun n : ℕ => x ^ n) atTop (𝓝 0) := by
  constructor
  · intro hx
    rw [(IsValuativeTopology.hasBasis_nhds_zero F).tendsto_right_iff]
    intro γ _
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hx γ
    filter_upwards [eventually_ge_atTop n] with m hm
    simp only [map_pow]
    exact (pow_le_pow_right_of_le_one' hx.le hm).trans_lt hn
  · intro h
    by_contra hx
    push Not at hx
    have hU : {y : F | valuation F y < ((1 : (ValueGroupWithZero F)ˣ) : ValueGroupWithZero F)} ∈
        𝓝 (0 : F) :=
      (IsValuativeTopology.hasBasis_nhds_zero F).mem_of_mem (i := 1) trivial
    obtain ⟨n, hn⟩ := (h.eventually hU).exists
    simp only [map_pow, Units.val_one] at hn
    exact (one_le_pow₀ hx).not_gt hn

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- An element has valuation at most one exactly when multiplication by it keeps the
elements of valuation less than one. -/
theorem valuation_le_one_iff_forall (x : F) :
    valuation F x ≤ 1 ↔ ∀ y : F, valuation F y < 1 → valuation F (x * y) < 1 := by
  constructor
  · intro hx y hy
    rw [map_mul]
    calc valuation F x * valuation F y ≤ 1 * valuation F y := by gcongr
      _ = valuation F y := one_mul _
      _ < 1 := hy
  · intro h
    by_contra hx
    push Not at hx
    have hx0 : x ≠ 0 := by
      rintro rfl
      simp at hx
    have hinv := h x⁻¹ (by rw [map_inv₀]; exact inv_lt_one_of_one_lt₀ hx)
    rw [mul_inv_cancel₀ hx0, map_one] at hinv
    exact lt_irrefl _ hinv

end Single

section Valuation

/-- In `ℤᵐ⁰`, an element less than one is at most `exp (-1)`. -/
private theorem le_exp_neg_one_of_lt_one {a : ℤᵐ⁰} (ha : a < 1) : a ≤ WithZero.exp (-1) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · exact zero_le
  · rw [← WithZero.exp_log ha0] at ha ⊢
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp] at ha
    rw [WithZero.exp_le_exp]
    omega

/-- Two surjective valuations to `ℤᵐ⁰` that are equivalent are equal. -/
theorem valuation_eq_of_isEquiv_of_surjective {R : Type*} [Field R]
    {w₁ w₂ : Valuation R ℤᵐ⁰} (h : w₁.IsEquiv w₂) (h₁ : Function.Surjective w₁)
    (h₂ : Function.Surjective w₂) : w₁ = w₂ := by
  have heq (a b : R) : w₁ a = w₁ b ↔ w₂ a = w₂ b := by
    rw [le_antisymm_iff, le_antisymm_iff, h a b, h b a]
  have hlt (a b : R) : w₁ a < w₁ b ↔ w₂ a < w₂ b := by
    rw [← not_le, ← not_le, h b a]
  obtain ⟨π, hπ⟩ := h₁ (WithZero.exp (-1))
  obtain ⟨z, hz⟩ := h₂ (WithZero.exp (-1))
  have hexp : WithZero.exp (-1 : ℤ) < 1 := by
    rw [← WithZero.exp_zero, WithZero.exp_lt_exp]
    omega
  have hπ1 : w₂ π < 1 := by
    have := (hlt π 1).1 (by rw [hπ, map_one]; exact hexp)
    rwa [map_one] at this
  have hz1 : w₁ z < 1 := by
    have := (hlt z 1).2 (by rw [hz, map_one]; exact hexp)
    rwa [map_one] at this
  have hπ2 : w₂ π = WithZero.exp (-1) := by
    refine le_antisymm (le_exp_neg_one_of_lt_one hπ1) ?_
    rw [← hz]
    exact (h z π).1 (hπ ▸ le_exp_neg_one_of_lt_one hz1)
  have hπ0 : π ≠ 0 := by
    rintro rfl
    rw [map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  ext x
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  have hw0 : w₁ x ≠ 0 := w₁.ne_zero_iff.mpr hx0
  set k := WithZero.log (w₁ x) with hk
  have hw : w₁ x = WithZero.exp k := (WithZero.exp_log hw0).symm
  have hmul : w₁ (x * π ^ k) = w₁ 1 := by
    rw [map_mul, map_zpow₀, hπ, hw, map_one, ← WithZero.exp_zsmul, ← WithZero.exp_add]
    simp
  have hmul2 := (heq _ _).1 hmul
  rw [map_mul, map_zpow₀, hπ2, map_one, ← WithZero.exp_zsmul] at hmul2
  rw [hw]
  have hne : WithZero.exp (k • (-1 : ℤ)) ≠ 0 := WithZero.exp_ne_zero
  have := (eq_mul_inv_iff_mul_eq₀ hne).2 hmul2
  rw [this, one_mul, ← WithZero.exp_neg]
  simp

end Valuation

section Transport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F']
variable (e : F ≃+* F') (he : Continuous e) (he' : Continuous e.symm)

include he he' in
/-- A homeomorphic ring isomorphism preserves the elements of valuation less than one. -/
theorem valuation_lt_one_map_iff (x : F) :
    valuation F' (e x) < 1 ↔ valuation F x < 1 := by
  let h : F ≃ₜ F' := ⟨e.toEquiv, he, he'⟩
  rw [valuation_lt_one_iff_tendsto_pow, valuation_lt_one_iff_tendsto_pow,
    h.isEmbedding.tendsto_nhds_iff (f := fun n : ℕ => x ^ n)]
  have h0 : h 0 = 0 := map_zero e
  have hf : (h ∘ fun n : ℕ => x ^ n) = fun n : ℕ => e x ^ n := by
    funext n
    exact map_pow e x n
  rw [h0, hf]

include he he' in
/-- A homeomorphic ring isomorphism preserves the elements of valuation at most one. -/
theorem valuation_le_one_map_iff (x : F) :
    valuation F' (e x) ≤ 1 ↔ valuation F x ≤ 1 := by
  rw [valuation_le_one_iff_forall, valuation_le_one_iff_forall]
  constructor
  · intro hx y hy
    have := hx (e y) ((valuation_lt_one_map_iff e he he' y).2 hy)
    rwa [← map_mul, valuation_lt_one_map_iff e he he'] at this
  · intro hx y' hy'
    obtain ⟨y, rfl⟩ := e.surjective y'
    rw [valuation_lt_one_map_iff e he he'] at hy'
    rw [← map_mul, valuation_lt_one_map_iff e he he']
    exact hx y hy'

include he he' in
/-- A homeomorphic ring isomorphism preserves the valuation order. -/
theorem valuation_le_map_iff (x y : F) :
    valuation F' (e x) ≤ valuation F' (e y) ↔ valuation F x ≤ valuation F y := by
  rcases eq_or_ne y 0 with rfl | hy
  · simp
  have hy' : e y ≠ 0 := (map_ne_zero e).mpr hy
  have hvy : 0 < valuation F y := zero_lt_iff.mpr ((valuation F).ne_zero_iff.mpr hy)
  have hvy' : 0 < valuation F' (e y) := zero_lt_iff.mpr ((valuation F').ne_zero_iff.mpr hy')
  rw [← div_le_one₀ hvy, ← div_le_one₀ hvy', ← map_div₀, ← map_div₀, ← map_div₀]
  exact valuation_le_one_map_iff e he he' (x / y)

include he he' in
/-- The valuation of `F` is the comap of the valuation of `F'`, up to equivalence: the
hypothesis of the semilinear naturality of the local Artin map. -/
theorem semilinearValuationCompatible :
    LocalClassFieldTheory.SemilinearValuationCompatible F F' e := by
  let _ : Algebra F F' := e.toRingHom.toAlgebra
  exact ⟨fun x y => (valuation_le_map_iff e he he' x y).symm⟩

include he he' in
/-- A homeomorphic ring isomorphism preserves the normalized valuation. -/
theorem normalizedMultiplicativeValuation_map (x : F) :
    FML.normalizedMultiplicativeValuation F' (e x) = FML.normalizedMultiplicativeValuation F x := by
  have h := valuation_eq_of_isEquiv_of_surjective
    (w₁ := (FML.normalizedMultiplicativeValuation F').comap e.toRingHom)
    (w₂ := FML.normalizedMultiplicativeValuation F)
    (fun a b => by
      change FML.normalizedMultiplicativeValuation F' (e a) ≤
          FML.normalizedMultiplicativeValuation F' (e b) ↔
        FML.normalizedMultiplicativeValuation F a ≤ FML.normalizedMultiplicativeValuation F b
      simp only [FML.normalizedMultiplicativeValuation, Valuation.map_apply]
      change (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F') _ ≤
          (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F') _ ↔
        (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) _ ≤
          (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt F) _
      exact (OrderIsoClass.map_le_map_iff _).trans
        ((valuation_le_map_iff e he he' a b).trans (OrderIsoClass.map_le_map_iff _).symm))
    (fun γ => by
      obtain ⟨y, hy⟩ := FML.normalizedMultiplicativeValuation_surjective F' γ
      exact ⟨e.symm y, by simpa using hy⟩)
    (FML.normalizedMultiplicativeValuation_surjective F)
  exact congrArg (fun w : Valuation F ℤᵐ⁰ => w x) h

include he he' in
/-- A homeomorphic ring isomorphism preserves the normalized additive order. -/
theorem ord_map (x : F) : FML.ord F' (e x) = FML.ord F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [FML.ord_of_ne_zero F' ((map_ne_zero e).mpr hx), FML.ord_of_ne_zero F hx,
    normalizedMultiplicativeValuation_map e he he']

/-- The ring isomorphism between the rings of integers induced by a homeomorphic ring
isomorphism. -/
def ringOfIntegersEquiv : FML.ringOfIntegers F ≃+* FML.ringOfIntegers F' where
  toFun x := ⟨e (x : F), by
    have := (valuation_le_one_map_iff e he he' x).2 ((Valuation.mem_integer_iff _ _).1 x.2)
    exact (Valuation.mem_integer_iff _ _).2 this⟩
  invFun y := ⟨e.symm (y : F'), by
    have h := (Valuation.mem_integer_iff _ _).1 y.2
    rw [← e.apply_symm_apply (y : F'), valuation_le_one_map_iff e he he'] at h
    exact (Valuation.mem_integer_iff _ _).2 h⟩
  left_inv x := Subtype.ext (e.symm_apply_apply (x : F))
  right_inv y := Subtype.ext (e.apply_symm_apply (y : F'))
  map_mul' x y := Subtype.ext (map_mul e (x : F) y)
  map_add' x y := Subtype.ext (map_add e (x : F) y)

include he he' in
/-- A homeomorphic ring isomorphism preserves the residue cardinality. -/
theorem residueCardinality_eq : residueCardinality F' = residueCardinality F :=
  (Nat.card_congr
    (IsLocalRing.ResidueField.mapEquiv (ringOfIntegersEquiv e he he')).toEquiv).symm

include he he' in
/-- A homeomorphic ring isomorphism preserves the residue-normalized absolute value. -/
theorem residueNormalizedAbsoluteValue_map (x : F) :
    residueNormalizedAbsoluteValue F' (e x) = residueNormalizedAbsoluteValue F x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [residueNormalizedAbsoluteValue_of_ne_zero F' ((map_ne_zero e).mpr hx),
    residueNormalizedAbsoluteValue_of_ne_zero F hx, normalizedMultiplicativeValuation_map e he he',
    residueCardinality_eq e he he']

end Transport

end Langlands.LocalField
