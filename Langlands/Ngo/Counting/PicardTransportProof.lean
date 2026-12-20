import Langlands.Ngo.Counting.PicardTransport

/-! # Change of coefficients on integral images and their quotients -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.AlgebraicGeometry.PointTopology
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

universe u

variable {F L E : Type u} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
  (G : GroupScheme (Spec (CommRingCat.of F))) (e : L ≃ₐ[F] E)

theorem rationalTransport_coeff (a : rationalPoints (baseChanged F L G)) :
    baseChangeCoeffEquiv F E G (rationalTransport G e a) =
      G.affinePointMap (CommAlgCat.ofHom e.toAlgHom) (baseChangeCoeffEquiv F L G a) := by
  exact (baseChangeCoeffEquiv F E G).apply_symm_apply
    (G.affinePointMap (CommAlgCat.ofHom e.toAlgHom) (baseChangeCoeffEquiv F L G a))

theorem rationalTransport_extend (a : rationalPoints G) :
    rationalTransport G e (rationalExtend F L G a) = rationalExtend F E G a := by
  apply (baseChangeCoeffEquiv F E G).injective
  rw [rationalTransport_coeff, baseChangeCoeffEquiv_rationalExtend,
    baseChangeCoeffEquiv_rationalExtend]
  let p := rationalCoeffEquiv F G a
  change Lie.affineMap G e.toAlgHom (Lie.affineMap G (Algebra.ofId F L) p) =
    Lie.affineMap G (Algebra.ofId F E) p
  rw [← Lie.affineMap_comp]
  have h : e.toAlgHom.comp (Algebra.ofId F L) = Algebra.ofId F E := by ext
  rw [h]

theorem rationalTransport_conjugate (σ : L ≃ₐ[F] L) (τ : E ≃ₐ[F] E)
    (h : ∀ z, e (σ z) = τ (e z)) (a : rationalPoints (baseChanged F L G)) :
    rationalTransport G e (rationalConjugate F L G σ a) =
      rationalConjugate F E G τ (rationalTransport G e a) := by
  apply (baseChangeCoeffEquiv F E G).injective
  rw [rationalTransport_coeff, baseChangeCoeffEquiv_rationalConjugate,
    baseChangeCoeffEquiv_rationalConjugate, rationalTransport_coeff]
  let p := baseChangeCoeffEquiv F L G a
  change Lie.affineMap G e.toAlgHom (Lie.affineMap G σ.toAlgHom p) =
    Lie.affineMap G τ.toAlgHom (Lie.affineMap G e.toAlgHom p)
  rw [← Lie.affineMap_comp, ← Lie.affineMap_comp]
  have he : e.toAlgHom.comp σ.toAlgHom = τ.toAlgHom.comp e.toAlgHom := AlgHom.ext h
  rw [he]

variable [ValuativeRel F] [ValuativeRel L] [ValuativeRel E]
  [ValuativeExtension F L] [ValuativeExtension F E]

private theorem extensionValuation (F L : Type u) [Field F] [Field L] [Algebra F L]
    [ValuativeRel F] [ValuativeRel L] [ValuativeExtension F L] :
    (ValuativeRel.valuation F).HasExtension (ValuativeRel.valuation L) := by
  constructor
  intro x y
  change ValuativeRel.valuation F x ≤ ValuativeRel.valuation F y ↔
    ValuativeRel.valuation L (algebraMap F L x) ≤ ValuativeRel.valuation L (algebraMap F L y)
  simp only [← Valuation.Compatible.vle_iff_le, ValuativeExtension.vle_iff_vle]

theorem rationalTransport_integral (M : IntegralModel ↥𝒪[F] F G)
    (he : ∀ z, e z ∈ Set.range (algebraMap ↥𝒪[E] E) ↔ z ∈ Set.range (algebraMap ↥𝒪[L] L))
    (a : rationalPoints (baseChanged F L G)) :
    rationalTransport G e a ∈ (M.baseChangeValued E).integralPoints ↔
      a ∈ (M.baseChangeValued L).integralPoints := by
  let := extensionValuation F L
  let := extensionValuation F E
  have h (p : G.affinePoints (CommAlgCat.of F L)) :
      G.affinePointMap (CommAlgCat.ofHom e.toAlgHom) p ∈
          (M.baseChange ↥𝒪[E] E).coefficientIntegralPoints F E ↔
        p ∈ (M.baseChange ↥𝒪[L] L).coefficientIntegralPoints F L := by
    rw [M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates ↥𝒪[E] E,
      M.mem_baseChange_coefficientIntegralPoints_iff_genericCoordinates ↥𝒪[L] L]
    apply forall_congr'
    intro x
    erw [G.affinePointEvaluation_map]
    exact he _
  have hi := h (baseChangeCoeffEquiv F L G a)
  rw [← rationalTransport_coeff, (M.baseChange ↥𝒪[E] E).mem_coefficientIntegralPoints_iff,
    (M.baseChange ↥𝒪[L] L).mem_coefficientIntegralPoints_iff,
    MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply] at hi
  exact hi

set_option maxHeartbeats 800000 in
/-- The transport on Picard points is natural for conjugation and projection. -/
theorem picardTransport : PicardTransportStatement.{u} := by
  intro F L E _ _ _ _ _ _ _ _ _ _ J M e he
  have hi := rationalTransport_integral J.toGrp e M he
  refine ⟨rationalTransport_extend J.toGrp e, hi, ?_⟩
  have hm : Subgroup.map (rationalTransport J.toGrp e).toMonoidHom
      (M.baseChangeValued L).integralPoints = (M.baseChangeValued E).integralPoints := by
    ext a
    constructor
    · rintro ⟨b, hb, rfl⟩
      exact (hi b).mpr hb
    · intro ha
      obtain ⟨b, rfl⟩ := (rationalTransport J.toGrp e).surjective a
      exact ⟨b, (hi b).mp ha, rfl⟩
  let q : PicardPoints M L ≃* PicardPoints M E :=
    QuotientGroup.congr _ _ (rationalTransport J.toGrp e) hm
  have hq (a) : q (picardClass M L a) = picardClass M E (rationalTransport J.toGrp e a) := rfl
  refine ⟨q, hq, ?_, ?_, ?_⟩
  · intro q' hq'
    apply MulEquiv.ext
    intro x
    obtain ⟨a, rfl⟩ := picardClass_surjective M L x
    exact (hq' a).trans (hq a).symm
  · intro σ τ h hσ hτ x
    obtain ⟨a, rfl⟩ := picardClass_surjective M L x
    rw [picardAut_class, hq, hq, picardAut_class, rationalTransport_conjugate _ _ _ _ h]
  · intro N p r hp hr q' hq' x
    obtain ⟨a, rfl⟩ := picardClass_surjective M L x
    rw [hp, hq, hr]
    exact hq' a

end Langlands.Ngo.Counting
