import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPFinitePlaceHeightProduct
import Langlands.Covering.KazhdanPatterson.KPUnramifiedTwist

/-! # The unramified height multiplier at a finite place -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open PrimitiveAdelicHeight GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (sectionMap)
open scoped Classical NNReal

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u w

variable {K : Type u} [Field K] [NumberField K] {s : ℕ}
  (v : Langlands.Global.FinitePlace K)

set_option hygiene false in
local notation "Fv" => AbsoluteValue.Completion (NumberField.HeightOneSpectrum.adicAbv K v)

set_option hygiene false in
local notation "q" => (Sum.inl v : KTheory.NumberFieldPlace K)

set_option hygiene false in
local notation "R" => (s + 1)

/-- The value of the height character at a local uniformizer in one diagonal position. -/
def kpFiniteHeightParameter (z : ℂ) : ℂˣ :=
  Units.mk0 (Complex.exp
    ((Real.log (IdeleAbsoluteValue.full K (kpPlaceIdeleInclusion q (kpFiniteUniformizer v)) : ℝ≥0) :
      ℂ) * z)) (Complex.exp_ne_zero _)

variable {n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) R) A)

set_option maxHeartbeats 600000 in
private theorem kpFinitePlace_isBorelIwasawaDiagonal
    (x : (D.localCocycle q).Extension) (b k : GeneralLinear R Fv) (t : Fin R → Fvˣ)
    (hx : x.right = b * k) (hb : b ∈ upperTriangularSubgroup R Fv)
    (ht : ∀ i, b i i = (t i : Fv))
    (hk : k ∈ Conductor.integralSubgroup (ValuativeRel.valuation Fv).integer s) :
    IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D (D.localEmbedding q x))
      (fun i => kpPlaceIdeleInclusion q (t i)) := by
  let b₀ := sectionMap (D.localCocycle q) b
  let k₀ := sectionMap (D.localCocycle q) k
  let β := kpNumberFieldAdelicProjection D (D.localEmbedding q b₀)
  let κ := kpNumberFieldAdelicProjection D (D.localEmbedding q k₀)
  have hβ : β ∈ upperTriangularSubgroup R (Adeles K) := by
    intro i j hij
    apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
    apply RestrictedProduct.ext
    intro w
    change kpAdeleEval w (β i j) = kpAdeleEval w 0
    rw [← kpAdelicGLEval_apply_val, map_zero]
    by_cases hw : w = q
    · subst w
      dsimp only [β]
      erw [kpAdelicGLEval_projection_localEmbedding_self]
      exact hb hij
    · dsimp only [β]
      erw [kpAdelicGLEval_projection_localEmbedding_of_ne D hw, Units.val_one]
      exact Matrix.one_apply_ne (Ne.symm (show j ≠ i from hij.ne))
  refine ⟨β, κ, ⟨?_, hβ, ?_⟩, ?_⟩
  · apply kpAdelicGL_ext
    intro w
    rw [map_mul]
    by_cases hw : w = q
    · subst w
      simp only [β, κ, kpAdelicGLEval_projection_localEmbedding_self]
      exact hx
    · simp only [β, κ, kpAdelicGLEval_projection_localEmbedding_of_ne D hw, mul_one]
  · apply (mem_standardCompact_iff K R κ).mpr
    refine ⟨?_, finite_mem_standardIntegral_of_forall_kpAdelicGLEval κ ?_⟩
    · dsimp only [κ]
      rw [infinite_kpNumberFieldAdelicProjection_localEmbedding]
      exact Subgroup.one_mem _
    · intro w
      by_cases hw : w = v
      · subst w
        dsimp only [κ]
        rw [kpAdelicGLEval_projection_localEmbedding_self]
        have hi := (Conductor.mem_integralSubgroup _ _ _).mp hk
        refine ⟨fun i j => ?_, fun i j => ?_⟩
        · apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
          change ‖k i j‖ ≤ 1
          simpa only [norm_one] using (KTheory.finitePlaceCompletion_vle_iff v _ (1 : Fv)).mp
            ((ValuativeRel.valuation Fv).vle_one_iff.mpr (hi.1 i j))
        · apply (mem_kpNumberFieldIntegralRings_iff_norm v _).mpr
          change ‖k⁻¹ i j‖ ≤ 1
          simpa only [norm_one] using (KTheory.finitePlaceCompletion_vle_iff v _ (1 : Fv)).mp
            ((ValuativeRel.valuation Fv).vle_one_iff.mpr (hi.2 i j))
      · dsimp only [κ]
        rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hw (Sum.inl.inj h))]
        exact Subgroup.one_mem _
  · intro i
    apply (kpNumberFieldAdeleEquiv (K := K)).symm.injective
    apply RestrictedProduct.ext
    intro w
    change kpAdeleEval w (β i i) = kpAdeleEval w (kpPlaceIdeleInclusion q (t i) : Adeles K)
    rw [← kpAdelicGLEval_apply_val]
    by_cases hw : w = q
    · subst w
      dsimp only [β]
      erw [kpAdelicGLEval_projection_localEmbedding_self, kpAdeleEval_kpPlaceIdeleInclusion_self]
      exact ht i
    · dsimp only [β]
      erw [kpAdelicGLEval_projection_localEmbedding_of_ne D hw, Units.val_one,
        Matrix.one_apply_eq, kpAdeleEval_kpPlaceIdeleInclusion_of_ne hw]

/-- The one-place adelic height is the Iwasawa multiplier for the local unramified twist. -/
def KPFinitePlaceUnramifiedHeightStatement : Prop :=
  ∀ (ν : Fin R → ℂ) (x : (D.localCocycle q).Extension),
    kpLocalHeightCharacter D ν q x =
      (kpUnramifiedIwasawaMultiplier (kpFiniteUniformizer_isUniformizingElement v)
        (fun i => kpFiniteHeightParameter v (ν i)) x.right : ℂ)

theorem kpFinitePlaceUnramifiedHeight : KPFinitePlaceUnramifiedHeightStatement v D := by
  intro ν x
  let hϖ := kpFiniteUniformizer_isUniformizingElement v
  let ell := Iwasawa.exponent hϖ (x.right : GeneralLinear R Fv)
  let t (i : Fin R) := kpFiniteUniformizer v ^ ell i
  obtain ⟨u, hu, k, hk, hx⟩ := Iwasawa.exists_eq_exponent hϖ (x.right : GeneralLinear R Fv)
  let b := u * Iwasawa.diagonalUnits t
  have hb : b ∈ upperTriangularSubgroup R Fv := by
    intro i j hij
    change (u.val * Matrix.diagonal fun i => (t i : Fv)) i j = 0
    rw [Matrix.mul_diagonal, hu.1 hij, zero_mul]
  have ht (i : Fin R) : b i i = (t i : Fv) := by
    change (u.val * Matrix.diagonal fun i => (t i : Fv)) i i = _
    rw [Matrix.mul_diagonal, hu.2 i, one_mul]
  have hdiag := kpFinitePlace_isBorelIwasawaDiagonal v D x b k t hx hb ht hk
  rw [kpLocalHeightCharacter, borelIwasawaHeightCharacter_eq_borelHeightCharacter ν hdiag,
    borelHeightCharacter_eq_exp_sum, Complex.exp_sum]
  change _ = (↑(∏ i, kpFiniteHeightParameter v (ν i) ^ ell i) : ℂ)
  rw [Units.coe_prod]
  apply Finset.prod_congr rfl
  intro i _
  rw [← Complex.ofReal_log (IdeleAbsoluteValue.full_pos K _).le]
  let a : (KTheory.placeCompletion K q)ˣ := kpFiniteUniformizer v
  have ht_pow : t i = a ^ ell i := rfl
  rw [ht_pow, map_zpow, map_zpow, Units.val_zpow_eq_zpow_val, NNReal.coe_zpow,
    Real.log_zpow, Complex.ofReal_mul, Complex.ofReal_intCast,
    Units.val_zpow_eq_zpow_val, kpFiniteHeightParameter, Units.val_mk0,
    ← Complex.exp_int_mul, mul_assoc]

end Langlands.KazhdanPatterson
