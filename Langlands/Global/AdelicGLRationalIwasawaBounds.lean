import Langlands.Global.AdelicBlockDeterminantCharacter
import Langlands.Global.AdelicGLIwasawaWeights
import Langlands.Global.PrimitiveAdelicGauss
import Langlands.LinearAlgebra.MatrixMinor
import Mathlib.Order.Interval.Finset.Fin

/-! # Rational tail bounds for the adelic Iwasawa decomposition -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Global.PrimitiveAdelicHeight

open Langlands.Archimedean.MatrixMinor
open NumberField
open scoped NNReal

private theorem minor_upperTriangular_tail_eq_zero {R : Type*} [CommRing R] {r : ℕ}
    {B : Matrix (Fin r) (Fin r) R} (hB : B.IsUpperTriangular) (i : Fin r)
    {T : Finset (Fin r)} (hcard : (Finset.Ici i).card = T.card)
    (hne : Finset.Ici i ≠ T) :
    minor B (Finset.Ici i) T = 0 := by
  have hn : ¬ T ⊆ Finset.Ici i := fun hs =>
    hne (Finset.eq_of_subset_of_card_le hs hcard.le).symm
  obtain ⟨j, hjT, hjS⟩ := Finset.not_subset.mp hn
  have hj : j ∈ Set.range (T.orderEmbOfFin hcard.symm) := by
    rw [Finset.range_orderEmbOfFin]
    exact hjT
  obtain ⟨j₀, rfl⟩ := hj
  rw [minor_eq rfl hcard.symm]
  apply Matrix.det_eq_zero_of_column_eq_zero j₀
  intro k
  exact hB (lt_of_lt_of_le (lt_of_not_ge (fun h => hjS (Finset.mem_Ici.mpr h)))
    (Finset.mem_Ici.mp (Finset.orderEmbOfFin_mem _ _ k)))

private theorem minor_upperTriangular_mul_tail {R : Type*} [CommRing R] {r : ℕ}
    {B : Matrix (Fin r) (Fin r) R} (hB : B.IsUpperTriangular)
    (k : Matrix (Fin r) (Fin r) R) (i : Fin r) {T : Finset (Fin r)}
    (hcard : (Finset.Ici i).card = T.card) :
    minor (B * k) (Finset.Ici i) T =
      (∏ j ∈ Finset.Ici i, B j j) * minor k (Finset.Ici i) T := by
  classical
  let S := Finset.Ici i
  have hdiag : minor B S S = ∏ j ∈ S, B j j := by
    rw [minor_eq rfl rfl, Matrix.det_of_isUpperTriangular]
    · exact prod_orderEmbOfFin S rfl (fun j => B j j)
    · intro a b hab
      exact hB ((S.orderEmbOfFin rfl).strictMono hab)
  change minor (B * k) S T = (∏ j ∈ S, B j j) * minor k S T
  rw [minor_mul B k rfl hcard.symm, Finset.sum_eq_single S, hdiag]
  · intro U hU hUS
    exact mul_eq_zero_of_left (minor_upperTriangular_tail_eq_zero hB i
      (Finset.mem_powersetCard.mp hU).2.symm hUS.symm) _
  · intro hn
    exact (hn (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S, rfl⟩)).elim

private theorem exists_nonzero_tailMinor {F : Type*} [Field F] {r : ℕ}
    (γ : Matrix.GeneralLinearGroup (Fin r) F) (i : Fin r) :
    ∃ T : Finset (Fin r), T.card = (Finset.Ici i).card ∧ minor γ.val (Finset.Ici i) T ≠ 0 := by
  classical
  let S := Finset.Ici i
  by_contra! h
  have h₁ : minor (γ.val * (γ⁻¹).val) S S = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one, minor_one, ite_eq_left rfl]
  rw [minor_mul _ _ rfl rfl] at h₁
  have h₀ : (∑ T ∈ Finset.powersetCard S.card Finset.univ,
      minor γ.val S T * minor (γ⁻¹).val T S) = 0 :=
    Finset.sum_eq_zero fun T hT => by
      rw [h T (Finset.mem_powersetCard.mp hT).2, zero_mul]
  exact zero_ne_one (h₀.symm.trans h₁)

universe u

variable (F : Type u) [Field F] [NumberField F] (r : ℕ)

private theorem finiteMinor_le_one (k : standardCompact F r) (S T : Finset (Fin r))
    (v : FinitePlace F) :
    ‖finiteProjection F v (minor (k : AdelicGL F r).val S T)‖ ≤ 1 := by
  have hk :=
    (FiniteAdelicGL.mem_standardIntegral F r (AdelicGL.finite F r k)).mp
      ((mem_standardCompact_iff F r k).mp k.property).2
  let A : Matrix (Fin r) (Fin r) (v.adicCompletionIntegers F) :=
    fun i j => ⟨finiteProjection F v ((k : AdelicGL F r) i j), hk.1 i j v⟩
  have hA : A.map (v.adicCompletionIntegers F).subtype =
      (k : AdelicGL F r).val.map (finiteProjection F v) := rfl
  rw [← minor_map, ← hA, minor_map]
  exact norm_le_one_of_mem (minor A S T).property

private theorem exists_infiniteMinor_bound :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ (k : standardCompact F r) (S T : Finset (Fin r))
      (v : InfinitePlace F), ‖infiniteProjection F v (minor (k : AdelicGL F r).val S T)‖ ≤ M := by
  let value (S T : Finset (Fin r)) (v : InfinitePlace F) (k : AdelicGL F r) :=
    ‖infiniteProjection F v (minor k.val S T)‖
  have hc : ∀ S T v, Continuous (value S T v) := fun S T v =>
    ((continuous_infiniteProjection F v).comp
      ((continuous_minor S T).comp Units.continuous_val)).norm
  have hcompact : IsCompact
      (⋃ S, ⋃ T, ⋃ v, value S T v '' (standardCompact F r : Set (AdelicGL F r))) :=
    isCompact_iUnion fun S => isCompact_iUnion fun T => isCompact_iUnion fun v =>
      (isCompact_standardCompact F r).image (hc S T v)
  obtain ⟨M, hM⟩ := hcompact.bddAbove
  refine ⟨max 1 M, le_max_left _ _, fun k S T v => le_trans (hM ?_) (le_max_right _ _)⟩
  exact Set.mem_iUnion.mpr ⟨S, Set.mem_iUnion.mpr ⟨T, Set.mem_iUnion.mpr ⟨v,
    ⟨k, k.property, rfl⟩⟩⟩⟩

private theorem full_le_of_local_bounds (z : Ideles F) {M : ℝ}
    (hfin : ∀ v, ‖finiteProjection F v z.val‖ ≤ 1)
    (hinf : ∀ v, ‖infiniteProjection F v z.val‖ ≤ M) :
    ((IdeleAbsoluteValue.full F z : ℝ≥0) : ℝ) ≤ M ^ Module.finrank ℚ F := by
  classical
  have hf : (∏ᶠ v, ‖z.val.2 v‖) ≤ 1 := by
    change (∏ᶠ v, ‖((ideleProductEquiv F z).2).val v‖) ≤ 1
    rw [finprod_eq_prod _ (NumberField.FiniteAdeleRing.hasFiniteMulSupport_norm
      (ideleProductEquiv F z).2)]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun v _ => hfin v)
  rw [IdeleAbsoluteValue.coe_full]
  calc
    _ ≤ (∏ v, ‖z.val.1 v‖ ^ v.mult) * 1 :=
      mul_le_mul_of_nonneg_left hf (Finset.prod_nonneg fun _ _ => by positivity)
    _ ≤ M ^ Module.finrank ℚ F := by
      rw [mul_one, ← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod₀ (fun _ _ => by positivity)
        (fun v _ => pow_le_pow_left₀ (norm_nonneg _) (hinf v) _)

/-- Inverse Iwasawa norm products over bottom-row segments are uniformly bounded on
the rational subgroup. -/
theorem exists_rational_iwasawaTailInv_le :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (γ : RationalGL F r) (i : Fin r),
      ((((∏ j ∈ Finset.Ici i, iwasawaNorm F r j (AdelicGL.rational F r γ))⁻¹ :
        ℝ≥0ˣ) : ℝ≥0) : ℝ) ≤ C := by
  classical
  obtain ⟨M, hM, hbound⟩ := exists_infiniteMinor_bound F r
  refine ⟨M ^ Module.finrank ℚ F, one_le_pow₀ hM, ?_⟩
  intro γ i
  obtain ⟨T, hT, hnonzero⟩ := exists_nonzero_tailMinor γ i
  obtain ⟨b, k, hγ, hb, hk⟩ := exists_isStandardIwasawaFactorization F r
    (AdelicGL.rational F r γ)
  let b₀ : GeneralLinear.upperTriangularSubgroup r (Adeles F) := ⟨b, hb⟩
  let k₀ : standardCompact F r := ⟨k, hk⟩
  let S := Finset.Ici i
  let m := minor γ.val S T
  let t : Ideles F := ∏ j ∈ S, upperTriangularDiagonal F r b₀ j
  let z : Ideles F := diagonalUnits F (Units.mk0 m hnonzero) / t
  have hminor : (diagonalUnits F (Units.mk0 m hnonzero)).val =
      t.val * minor k.val S T := by
    change (algebraMap F (Adeles F)) m = _
    rw [← minor_map]
    change minor (AdelicGL.rational F r γ).val S T = _
    rw [hγ, Units.val_mul, minor_upperTriangular_mul_tail hb k.val i hT.symm]
    have ht : t.val = ∏ j ∈ S, b j j :=
      map_prod (Units.coeHom (Adeles F)) (upperTriangularDiagonal F r b₀) S
    rw [ht]
  have hz : z.val = minor k.val S T := by
    apply t.isUnit.mul_left_cancel
    calc
      t.val * z.val = (diagonalUnits F (Units.mk0 m hnonzero)).val := by
        rw [← Units.val_mul, show t * z = diagonalUnits F (Units.mk0 m hnonzero) by
          change t * (diagonalUnits F (Units.mk0 m hnonzero) / t) = _
          rw [mul_comm, div_mul_cancel]]
      _ = _ := hminor
  have hfull : IdeleAbsoluteValue.full F z =
      (∏ j ∈ S, iwasawaNorm F r j (AdelicGL.rational F r γ))⁻¹ := by
    have hnorm (j : Fin r) : iwasawaNorm F r j (AdelicGL.rational F r γ) =
        IdeleAbsoluteValue.full F (upperTriangularDiagonal F r b₀ j) := by
      rw [hγ]
      exact iwasawaNorm_borel_mul_compact F r j b₀ k₀
    simp only [z, map_div, IdeleAbsoluteValue.full_diagonalUnits, one_div, hnorm, t, map_prod]
  rw [← hfull]
  exact full_le_of_local_bounds F z
    (fun v => hz ▸ finiteMinor_le_one F r k₀ S T v)
    (fun v => hz ▸ hbound k₀ S T v)

/-- The product of all Iwasawa norms is the norm of the adelic determinant. -/
theorem prod_iwasawaNorm (g : AdelicGL F r) :
    (∏ i, iwasawaNorm F r i g) = AdelicBlockDeterminantCharacter.determinantNorm F r g := by
  obtain ⟨b, k, hg, hb, hk⟩ := exists_isStandardIwasawaFactorization F r g
  let b₀ : GeneralLinear.upperTriangularSubgroup r (Adeles F) := ⟨b, hb⟩
  let k₀ : standardCompact F r := ⟨k, hk⟩
  let d := AdelicBlockDeterminantCharacter.determinantNorm F r
  have hdk : d k = 1 :=
    Langlands.RankinSelberg.LastRowReduction.eq_one_of_isCompact d.toMonoidHom d.continuous
      (standardCompact F r) (isCompact_standardCompact F r) hk
  have hdb : AdelicGL.determinant F r b = ∏ i, upperTriangularDiagonal F r b₀ i := by
    apply Units.ext
    rw [Units.coe_prod]
    exact Matrix.det_of_isUpperTriangular hb
  change (∏ i, iwasawaNorm F r i g) = d g
  rw [hg, map_mul, hdk, mul_one]
  calc
    _ = ∏ i, IdeleAbsoluteValue.full F (upperTriangularDiagonal F r b₀ i) :=
      Finset.prod_congr rfl fun i _ => iwasawaNorm_borel_mul_compact F r i b₀ k₀
    _ = d b := by
      change _ = IdeleAbsoluteValue.full F (AdelicGL.determinant F r b)
      rw [hdb, map_prod]

/-- The real logarithm of an Iwasawa norm coordinate. -/
def iwasawaLog (g : AdelicGL F r) (j : Fin r) : ℝ :=
  Real.log (((iwasawaNorm F r j g : ℝ≥0ˣ) : ℝ≥0) : ℝ)

theorem sum_iwasawaLog_rational (γ : RationalGL F r) :
    ∑ j, iwasawaLog F r (AdelicGL.rational F r γ) j = 0 := by
  simp only [iwasawaLog]
  rw [← Real.log_prod (fun j _ =>
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (iwasawaNorm F r j _).ne_zero)).ne')]
  rw [← NNReal.coe_prod, ← Units.coe_prod, prod_iwasawaNorm,
    AdelicBlockDeterminantCharacter.determinantNorm_rational]
  simp

/-- All proper prefix sums of the Iwasawa logarithms have a uniform upper bound
on the rational subgroup. -/
theorem exists_rational_iwasawaPrefixLog_le :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (γ : RationalGL F r) (i : Fin r),
      ∑ j ∈ Finset.Iio i, iwasawaLog F r (AdelicGL.rational F r γ) j ≤ B := by
  obtain ⟨C, hC, hbound⟩ := exists_rational_iwasawaTailInv_le F r
  refine ⟨Real.log C, Real.log_nonneg hC, fun γ i => ?_⟩
  let x (j : Fin r) := iwasawaNorm F r j (AdelicGL.rational F r γ)
  have hcompl : (Finset.Ici i)ᶜ = Finset.Iio i := by
    ext j
    simp
  have hprod : ∏ j ∈ Finset.Iio i, x j = (∏ j ∈ Finset.Ici i, x j)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    rw [← hcompl, Finset.prod_compl_mul_prod, prod_iwasawaNorm,
      AdelicBlockDeterminantCharacter.determinantNorm_rational]
  change ∑ j ∈ Finset.Iio i, Real.log ((x j : ℝ≥0) : ℝ) ≤ Real.log C
  rw [← Real.log_prod (fun j _ =>
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (x j).ne_zero)).ne'),
    ← NNReal.coe_prod, ← Units.coe_prod, hprod]
  exact Real.strictMonoOn_log.monotoneOn
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _)))
    (zero_lt_one.trans_le hC) (hbound γ i)

end Langlands.Global.PrimitiveAdelicHeight
