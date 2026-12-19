import Langlands.Endoscopy.Weighted.TameGrading
import Langlands.Geometry.Building.TorusFiltration.TameGalois

/-! # Single tame roots of the uniformizer over the maximal unramified extension -/

noncomputable section

namespace Langlands.Endoscopy.Weighted

open IsLocalRing Polynomial
open Langlands.LocalField Langlands.LocalGalois.Separable Henniart.Laumon
open scoped ValuativeRel IntermediateField

universe u v

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

section Base

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- A natural number prime to the residue characteristic is a unit of the integers of the
maximal unramified extension. -/
theorem isUnit_natCast_fixedFieldIntegers {n : ℕ}
    (hn : ¬ ringChar (LocalField.ResidueField F) ∣ n) :
    IsUnit (n : fixedFieldIntegers F) := by
  let : Algebra (LocalField.ResidueField F) (ResidueField (fixedFieldIntegers F)) :=
    (residueToFixedField F).toAlgebra
  have h₁ : (n : ResidueField (fixedFieldIntegers F)) ≠ 0 := by
    rw [Ne, CharP.cast_eq_zero_iff (ResidueField (fixedFieldIntegers F))
      (ringChar (ResidueField (fixedFieldIntegers F))),
      ← Algebra.ringChar_eq (LocalField.ResidueField F) (ResidueField (fixedFieldIntegers F))]
    exact hn
  rw [← residue_ne_zero_iff_isUnit, map_natCast]
  exact h₁

/-- A root of unity of the separable closure whose order is a unit of the unramified integers
lies in the maximal unramified extension. -/
theorem mem_inertiaFixedField_of_pow_eq_one {n : ℕ} (hn : IsUnit (n : fixedFieldIntegers F))
    {x : SeparableClosure F} (hx : x ^ n = 1) : x ∈ inertiaFixedField F :=
  Langlands.Geometry.Building.mem_inertiaFixedField_of_pow_eq_one_of_isUnit F
    (by simpa using hn.map (fixedFieldIntegerInclusion F)) hx

/-- Two `n`-th roots of unity of the unramified integers with the same residue are equal when
`n` is a unit. -/
theorem fixedFieldIntegers_eq_of_pow_eq_one_of_residue_eq {n : ℕ}
    (hn : IsUnit (n : fixedFieldIntegers F))
    {a b : fixedFieldIntegers F} (ha : a ^ n = 1) (hb : b ^ n = 1)
    (h : residue (fixedFieldIntegers F) a = residue (fixedFieldIntegers F) b) : a = b :=
  eq_of_pow_eq_one_of_sub_mem hn ha hb (by rw [← residue_eq_zero_iff, RingHom.map_sub, h, sub_self])

/-- Every `n`-th root of unity of the residue field of the unramified integers is the residue of
an `n`-th root of unity when `n` is a unit (Hensel's lemma). -/
theorem exists_pow_eq_one_residue_eq {n : ℕ} (hn : IsUnit (n : fixedFieldIntegers F))
    {z : ResidueField (fixedFieldIntegers F)} (hz : z ^ n = 1) :
    ∃ a : fixedFieldIntegers F, a ^ n = 1 ∧ residue (fixedFieldIntegers F) a = z := by
  let : HenselianLocalRing (fixedFieldIntegers F) := fixedFieldIntegersIsHenselian F
  obtain ⟨a₀, rfl⟩ := residue_surjective z
  have hn0 : n ≠ 0 := by
    rintro rfl
    simp at hn
  have ha₀ : IsUnit a₀ := by
    rw [← residue_ne_zero_iff_isUnit]
    intro h
    rw [h, zero_pow hn0] at hz
    exact zero_ne_one hz
  let f : (fixedFieldIntegers F)[X] := X ^ n - C 1
  have hf : f.Monic := monic_X_pow_sub_C 1 hn0
  have h₁ : f.eval a₀ ∈ maximalIdeal (fixedFieldIntegers F) := by
    rw [← residue_eq_zero_iff]
    simp [f, hz]
  have h₂ : IsUnit (f.derivative.eval a₀) := by
    simp only [f, derivative_sub, derivative_X_pow, derivative_C, sub_zero, eval_mul, eval_C,
      eval_pow, eval_X]
    exact hn.mul (ha₀.pow _)
  obtain ⟨a, ha, ha'⟩ := HenselianLocalRing.is_henselian f hf a₀ h₁ h₂
  refine ⟨a, ?_, ?_⟩
  · simpa [f, IsRoot, sub_eq_zero] using ha
  · rw [← sub_eq_zero, ← RingHom.map_sub, residue_eq_zero_iff]
    exact ha'

end Base

section Frame

variable {k : Type v} [Field k] [Finite k] {F : Type u} [Field F]
  [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The residue coordinates identify the residue characteristic with that of `k`. -/
theorem FieldFrame.ringChar_residue (A : FieldFrame k F) :
    ringChar (LocalField.ResidueField F) = ringChar k := by
  let : Algebra (LocalField.ResidueField F) k := A.residue.toRingHom.toAlgebra
  exact Algebra.ringChar_eq _ _

/-- A natural number prime to the characteristic of `k` is a unit of the unramified integers. -/
theorem FieldFrame.isUnit_natCast (A : FieldFrame k F) {n : ℕ} (hn : ¬ ringChar k ∣ n) :
    IsUnit (n : fixedFieldIntegers F) :=
  isUnit_natCast_fixedFieldIntegers (by rw [A.ringChar_residue]; exact hn)

/-- The chosen uniformizer is nonzero. -/
theorem FieldFrame.baseUniformizer_ne_zero (A : FieldFrame k F) : A.uniformizer ≠ 0 := by
  intro h
  have h₁ := A.ord_uniformizer
  rw [h, FML.ord_zero] at h₁
  exact WithTop.top_ne_coe h₁

/-- The chosen uniformizer as an element of the valuation ring. -/
def FieldFrame.integerUniformizer (A : FieldFrame k F) : 𝒪[F] :=
  ⟨A.uniformizer, (FML.ord_nonneg_iff_mem_integer F _).mp (by
    rw [A.ord_uniformizer]
    exact zero_le_one)⟩

/-- The chosen uniformizer is a uniformizer of the valuation ring. -/
theorem FieldFrame.irreducible_integerUniformizer (A : FieldFrame k F) :
    Irreducible A.integerUniformizer := by
  apply (IsDiscreteValuationRing.irreducible_iff_uniformizer _).mpr
  let a := A.integerUniformizer
  let v := ValuativeRel.valuation F
  have ha : (a : F) = A.uniformizer := rfl
  have hPos (z : 𝒪[F]) : z ∈ maximalIdeal (𝒪[F]) ↔ 0 < FML.ord F (z : F) := by
    change z ∈ maximalIdeal v.valuationSubring ↔ _
    rw [Valuation.mem_maximalIdeal_iff _ v, ← v.vlt_one_iff, ← FML.ord_lt_ord_iff, FML.ord_one]
  apply le_antisymm
  · intro z hz
    have hOrd := (hPos z).mp hz
    have hOrd' : 1 ≤ FML.ord F (z : F) := by
      rcases eq_or_ne (FML.ord F (z : F)) ⊤ with h | h
      · rw [h]
        exact le_top
      · obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp h
        rw [← hn] at hOrd ⊢
        exact_mod_cast (show 1 ≤ n by exact Int.add_one_le_iff.mpr (by exact_mod_cast hOrd))
    change z ∈ (Ideal.span {a} : Set 𝒪[F])
    rw [Valuation.integer.coe_span_singleton_eq_setOfPred_le_v_coe]
    apply (v.vle_iff_le).mp
    apply (FML.ord_le_ord_iff F (a : F) (z : F)).mp
    rwa [ha, A.ord_uniformizer]
  · apply (Ideal.span_singleton_le_iff_mem _).mpr
    rw [hPos, ha, A.ord_uniformizer]
    exact zero_lt_one

/-- The chosen uniformizer generates the maximal ideal of the unramified integers. -/
theorem FieldFrame.maximalIdeal_fixedFieldIntegers_eq (A : FieldFrame k F) :
    maximalIdeal (fixedFieldIntegers F) =
      Ideal.span {integerToFixedField F A.integerUniformizer} :=
  UnramifiedCompletion.maximalIdeal_before_eq_span_uniformizer F
    A.irreducible_integerUniformizer

/-- `X ^ n - ϖ` is irreducible over the maximal unramified extension for every `n ≠ 0`, by the
Eisenstein criterion at the maximal ideal of the unramified integers. -/
theorem FieldFrame.irreducible_X_pow_sub_C (A : FieldFrame k F) {n : ℕ} (hn : n ≠ 0) :
    Irreducible (X ^ n - C (algebraMap F (inertiaFixedField F) A.uniformizer)) := by
  let : IsDiscreteValuationRing (fixedFieldIntegers F) :=
    fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)
  let π : fixedFieldIntegers F := integerToFixedField F A.integerUniformizer
  have hspan := A.maximalIdeal_fixedFieldIntegers_eq
  have hπm : π ∈ maximalIdeal (fixedFieldIntegers F) := by
    rw [hspan]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hπ₀ : π ≠ 0 := by
    intro h
    have h₁ : (π : inertiaFixedField F) = algebraMap F (inertiaFixedField F) A.uniformizer := rfl
    rw [h, ZeroMemClass.coe_zero] at h₁
    exact A.baseUniformizer_ne_zero ((map_eq_zero _).mp h₁.symm)
  let f : (fixedFieldIntegers F)[X] := X ^ n - C π
  have hmonic : f.Monic := monic_X_pow_sub_C π hn
  have hdeg : f.natDegree = n := natDegree_X_pow_sub_C
  have hE : f.IsEisensteinAt (maximalIdeal (fixedFieldIntegers F)) := by
    refine hmonic.isEisensteinAt_of_mem_of_notMem (maximalIdeal.isMaximal _).ne_top ?_ ?_
    · intro m hm
      rw [hdeg] at hm
      have hmn : m ≠ n := hm.ne
      simp only [f, coeff_sub, coeff_X_pow, coeff_C, hmn, ↓reduceIte, zero_sub]
      split_ifs
      · exact neg_mem hπm
      · simp
    · have h0n : (0 : ℕ) ≠ n := Ne.symm hn
      simp only [f, coeff_sub, coeff_X_pow, coeff_C, h0n, ↓reduceIte, zero_sub]
      rw [hspan, Ideal.span_singleton_pow, Ideal.mem_span_singleton, dvd_neg]
      intro h
      have h₁ : π * π ∣ π * 1 := by simpa [pow_two] using h
      have h₂ : IsUnit π := isUnit_of_dvd_one ((mul_dvd_mul_iff_left hπ₀).mp h₁)
      exact hπm h₂
  have hirr : Irreducible f := hE.irreducible (maximalIdeal.isMaximal _).isPrime
    hmonic.isPrimitive (by rw [hdeg]; exact Nat.pos_of_ne_zero hn)
  have h : Irreducible (f.map (algebraMap (fixedFieldIntegers F) (inertiaFixedField F))) :=
    hmonic.irreducible_iff_irreducible_map_fraction_map.mp hirr
  convert h using 1
  simp [f, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C]
  rfl

variable {A : FieldFrame k F}

/-- The chosen root `ϖ_e` is a root of `X ^ e - ϖ` over the maximal unramified extension. -/
theorem TameFrame.aeval_root (B : TameFrame A) (e : TameIndex (ringChar k)) :
    aeval (B.root e) (X ^ e.val - C (algebraMap F (inertiaFixedField F) A.uniformizer)) = 0 := by
  rw [map_sub, map_pow, aeval_X, aeval_C, ← IsScalarTower.algebraMap_apply, B.root_pow, sub_self]

/-- The minimal polynomial of `ϖ_e` over the maximal unramified extension is `X ^ e - ϖ`. -/
theorem TameFrame.minpoly_root (B : TameFrame A) (e : TameIndex (ringChar k)) :
    minpoly (inertiaFixedField F) (B.root e) =
      X ^ e.val - C (algebraMap F (inertiaFixedField F) A.uniformizer) :=
  (minpoly.eq_of_irreducible_of_monic (A.irreducible_X_pow_sub_C e.prop.1.ne')
    (B.aeval_root e) (monic_X_pow_sub_C _ e.prop.1.ne')).symm

/-- `ϖ_e` generates an extension of degree `e` of the maximal unramified extension. -/
theorem TameFrame.finrank_adjoin_root (B : TameFrame A) (e : TameIndex (ringChar k)) :
    Module.finrank (inertiaFixedField F) (inertiaFixedField F)⟮B.root e⟯ = e.val := by
  have hint : IsIntegral (inertiaFixedField F) (B.root e) :=
    ⟨_, monic_X_pow_sub_C _ e.prop.1.ne', B.aeval_root e⟩
  rw [IntermediateField.adjoin.finrank hint, B.minpoly_root e, natDegree_X_pow_sub_C]

/-- The chosen roots are nonzero. -/
theorem TameFrame.tameRoot_ne_zero (B : TameFrame A) (e : TameIndex (ringChar k)) :
    B.root e ≠ 0 := by
  intro h
  have h₁ := B.root_pow e
  rw [h, zero_pow e.prop.1.ne'] at h₁
  exact A.baseUniformizer_ne_zero ((map_eq_zero _).mp h₁.symm)

/-- The chosen roots lie in the tame field. -/
theorem TameFrame.root_mem_tameField (B : TameFrame A) (e : TameIndex (ringChar k)) :
    B.root e ∈ B.tameField :=
  (le_sup_right : IntermediateField.adjoin F (Set.range B.root) ≤ B.tameField)
    (IntermediateField.subset_adjoin F _ ⟨e, rfl⟩)

end Frame

end Langlands.Endoscopy.Weighted
