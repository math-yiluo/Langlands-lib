import Langlands.Stabilization.Local.RealInversionPlace
import Langlands.Global.NormOneIdeleClassCompact
import Langlands.Global.PrincipalAdelesDiscreteProof
import Langlands.Global.HeckeNormPowerGaloisInvariance

/-! # Compactness of the quotient by norm products -/

noncomputable section
namespace Langlands.Stabilization.Local.RealInversion

open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Global.IdeleAbsoluteValue NumberField.InfinitePlace.Completion
open scoped NNReal

universe u

variable {F E : Type u} [Field F] [NumberField F] [Field E] [NumberField E]
  {w : InfinitePlace E}

private theorem closed_principal (E : Type u) [Field E] [NumberField E] :
    IsClosed (principalIdeles E : Set (Ideles E)) := by
  have h : (principalIdeles E : Set (Ideles E)) =
      Units.val ⁻¹' (principalAdeles E : Set (Adeles E)) := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact ⟨y.val, rfl⟩
    · rintro ⟨y, hy⟩
      change diagonal E y = x.val at hy
      have hy0 : y ≠ 0 := by
        rintro rfl
        have : Nontrivial (Adeles E) :=
          (NumberField.AdeleRing.algebraMap_injective (NumberField.RingOfIntegers E) E).nontrivial
        exact x.ne_zero (hy.symm.trans (map_zero _))
      exact ⟨Units.mk0 y hy0, Units.ext hy⟩
  rw [h]
  exact (principalAdeles_isClosed E).preimage Units.continuous_val

def positiveUnit : ℝ≥0ˣ →ₜ* ℂˣ where
  toMonoidHom := Units.map (Complex.ofRealHom.comp NNReal.toRealHom).toMonoidHom
  continuous_toFun := (Complex.continuous_ofReal.comp NNReal.continuous_coe).units_map _

def positiveSqrt : ℝ≥0ˣ →ₜ* ℝ≥0ˣ where
  toMonoidHom := Units.map NNReal.sqrtHom.toMonoidHom
  continuous_toFun := NNReal.continuous_sqrt.units_map _

theorem positiveSqrt_sq (x : ℝ≥0ˣ) : positiveSqrt x ^ 2 = x := by
  apply Units.ext
  rw [Units.val_pow_eq_pow_val]
  exact NNReal.sq_sqrt x.val

private theorem absolute_single (h : w.IsComplex) (r : ℝ≥0ˣ) :
    ideleClass E (atComplex h (positiveUnit r)) = r ^ 2 := by
  apply Units.ext
  apply NNReal.eq
  let y := complexUnit h (positiveUnit r)
  have hn := (isometry_extensionEmbedding w).norm_map_of_map_zero
    (map_zero (extensionEmbedding w)) y.val
  rw [embedding_complexUnit] at hn
  change ‖((r.val : ℝ) : ℂ)‖ = ‖y.val‖ at hn
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg r.val.coe_nonneg] at hn
  change ((ideleClass E (infiniteClassInclusion E w y) : ℝ≥0) : ℝ) = _
  rw [coe_ideleClass_infiniteClassInclusion, h.mult_eq_two, ← hn,
    Units.val_pow_eq_pow_val, NNReal.coe_pow]

variable [Algebra F E] (σ : E ≃ₐ[F] E)

private theorem absolute_product (a : IdeleClasses E) :
    ideleClass E (normProduct σ a) = (ideleClass E a) ^ 2 := by
  have ha : ideleClass E (ideleClassEquiv σ.toRingEquiv a) = ideleClass E a := by
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective a
    exact full_ideleEquiv_algEquiv σ x
  change ideleClass E (a * ideleClassEquiv σ.toRingEquiv a) = _
  rw [map_mul, ha, sq]

/-- Remove a norm product of the required absolute value, leaving a representative
in the compact kernel of the idèle absolute value. -/
theorem compact_quotient (h : w.IsComplex) :
    IsClosed ((normProduct σ).range : Set (IdeleClasses E)) ∧
    CompactSpace (IdeleClasses E ⧸ (normProduct σ).range) := by
  have : IsClosed (principalIdeles E : Set (Ideles E)) := closed_principal E
  let K := (ideleClass E).toMonoidHom.ker
  have hK : IsCompact (K : Set (IdeleClasses E)) := NormOneIdeleClass.isCompact_ker_ideleClass E
  let P := normProduct σ
  have hP : Continuous P := continuous_id.mul (ideleClassEquiv σ.toRingEquiv).continuous
  let s := (atComplex h).comp (positiveUnit.comp (positiveSqrt.comp positiveSqrt))
  have hs (r : ℝ≥0ˣ) : ideleClass E (P (s r)) = r := by
    change ideleClass E (normProduct σ (atComplex h (positiveUnit (positiveSqrt (positiveSqrt r))))) = r
    rw [absolute_product, absolute_single, positiveSqrt_sq, positiveSqrt_sq]
  let f (a : IdeleClasses E) := a / P (s (ideleClass E a))
  have hf : Continuous f := continuous_id.div' (hP.comp (s.continuous.comp (ideleClass E).continuous))
  have hfK (a : IdeleClasses E) : f a ∈ K := by
    change ideleClass E (a / P (s (ideleClass E a))) = 1
    rw [map_div, hs, div_self']
  constructor
  · have heq : (P.range : Set (IdeleClasses E)) = f ⁻¹' (P '' (K : Set (IdeleClasses E))) := by
      ext a
      constructor
      · rintro ⟨b, rfl⟩
        let c := b / s (ideleClass E (P b))
        have hc : P c = f (P b) := map_div P _ _
        refine ⟨c, ?_, hc⟩
        have hc1 : ideleClass E (normProduct σ c) = 1 := by
          rw [show normProduct σ c = f (P b) from hc]
          exact hfK _
        rw [absolute_product] at hc1
        change ideleClass E c = 1
        apply Units.ext
        have := congrArg Units.val hc1
        rw [Units.val_pow_eq_pow_val, Units.val_one] at this
        exact (pow_eq_one_iff_of_nonneg zero_le (by decide : 2 ≠ 0)).mp this
      · rintro ⟨b, _, hb⟩
        refine ⟨b * s (ideleClass E a), ?_⟩
        rw [map_mul, hb]
        exact div_mul_cancel _ _
    exact heq.symm ▸ (hK.image hP).isClosed.preimage hf
  · have : P.range.Normal := by
      constructor
      intro a ha b
      rwa [mul_comm b a, mul_assoc, mul_inv_cancel, mul_one]
    let q := QuotientGroup.mk' P.range
    have hq : q '' (K : Set (IdeleClasses E)) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro z
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective z
      refine ⟨f a, hfK a, ?_⟩
      have hqP (b : IdeleClasses E) : q (P b) = 1 :=
        (QuotientGroup.eq_one_iff _).mpr ⟨b, rfl⟩
      unfold f
      rw [map_div, hqP, div_one]
      rfl
    exact ⟨hq ▸ hK.image (show Continuous q from QuotientGroup.continuous_mk)⟩

end Langlands.Stabilization.Local.RealInversion
