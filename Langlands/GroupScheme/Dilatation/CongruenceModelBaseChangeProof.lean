import Langlands.AlgebraicGeometry.AffineQuotientPullback
import Langlands.Galois.Local.SeparableUnramifiedCompletion
import Langlands.GroupScheme.Descent.ValuationIntegerCover
import Langlands.GroupScheme.Dilatation.CongruenceModelBaseChangeStatement
import Langlands.GroupScheme.IntegralModel.BaseChangeCoefficientHom
import Langlands.GroupScheme.IntegralModel.CongruenceLieUnramified

/-! # Integral points of a congruence model after flat local base change

This file proves `CongruenceModelBaseChangeIntegralPointsStatement`, the case of a
local test ring of Kaletha–Prasad, Lemma A.5.13(3) and Remark A.5.14, and its
specialization to the maximal unramified extension of a nonarchimedean local field.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.GroupScheme.IntegralModel

section QuotientTest

variable {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
  [Algebra R A] [IsLocalHom (algebraMap R A)]

/-- When `𝔪_R A = 𝔪_A`, the spectra of `A / 𝔪_A ^ n`, `R / 𝔪_R ^ n`, `A` and `R`
form a pullback square. -/
private theorem congruenceBaseMap_isPullback
    (h𝔪 : (IsLocalRing.maximalIdeal R).map (algebraMap R A) = IsLocalRing.maximalIdeal A)
    (n : ℕ+) :
    IsPullback (Spec.map (CommRingCat.ofHom (congruenceRingMap (algebraMap R A) n)))
      (congruenceBaseMap A n) (congruenceBaseMap R n) (Spec.algebraMap R A) := by
  let J := IsLocalRing.maximalIdeal R ^ (n : ℕ)
  have heq : J.map (algebraMap R A) = IsLocalRing.maximalIdeal A ^ (n : ℕ) := by
    simp only [J, Ideal.map_pow, h𝔪]
  have hcart (I : Ideal A) (hI : J.map (algebraMap R A) = I) :
      IsPullback
        (Spec.map (CommRingCat.ofHom (Ideal.quotientMap I (algebraMap R A)
          (by rw [← hI]; exact Ideal.le_comap_map))))
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))
        (congruenceBaseMap R n) (Spec.algebraMap R A) := by
    subst I
    exact isPullback_SpecMap_of_isPushout _ _ _ _
      (Langlands.AlgebraicGeometry.isPushout_quotient_map (algebraMap R A) J)
  exact hcart _ heq

end QuotientTest

section Reduction

variable {R A : Type u} [CommRing R] [IsLocalRing R] [CommRing A] [IsLocalRing A]
  [Algebra R A] [IsLocalHom (algebraMap R A)]

/-- Two morphisms over `S` agree after pullback along `b` exactly when they agree
after composition with the first projection of the pullback of their source. -/
private theorem pullback_map_eq_iff {S T : Scheme.{u}} (b : T ⟶ S)
    {X Y : Over S} (x y : X ⟶ Y) :
    (Over.pullback b).map x = (Over.pullback b).map y ↔
      pullback.fst X.hom b ≫ x.left = pullback.fst X.hom b ≫ y.left := by
  constructor
  · intro h
    have h' := congrArg (fun f => f.left ≫ pullback.fst Y.hom b) h
    simpa only [Over.pullback_map_left, pullback.lift_fst] using h'
  · intro h
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · simpa only [Over.pullback_map_left, pullback.lift_fst] using h
    · simp only [Over.pullback_map_left, pullback.lift_snd]

/-- When `𝔪_R A = 𝔪_A`, two `A`-sections of the base change of `X` to `A` have
the same reduction modulo `𝔪_A ^ n` exactly when the corresponding `A`-points of
`X` have the same pullback along the quotient `R → R / 𝔪_R ^ n`. -/
private theorem reductionAt_baseChange_eq_iff
    (h𝔪 : (IsLocalRing.maximalIdeal R).map (algebraMap R A) = IsLocalRing.maximalIdeal A)
    (n : ℕ+) (X : GroupScheme (Spec (CommRingCat.of R)))
    (z w : rationalPoints ((Langlands.GroupScheme.baseChange (Spec.algebraMap R A)).obj X)) :
    baseChangeSectionHom (congruenceBaseMap A n) _ z =
        baseChangeSectionHom (congruenceBaseMap A n) _ w ↔
      (Over.pullback (congruenceBaseMap R n)).map
          (baseChangeBasePointsEquiv (Spec.algebraMap R A) X z) =
        (Over.pullback (congruenceBaseMap R n)).map
          (baseChangeBasePointsEquiv (Spec.algebraMap R A) X w) := by
  let b := Spec.algebraMap R A
  let e := baseChangeBasePointsEquiv b X
  let X' := (Langlands.GroupScheme.baseChange b).obj X
  let d := congruenceBaseMap A n
  let c := congruenceBaseMap R n
  let i := (congruenceBaseMap_isPullback h𝔪 n).flip.isoPullback
  have hproj : i.hom ≫ pullback.fst b c = d :=
    IsPullback.isoPullback_hom_fst _
  have hrestrict (v : rationalPoints X') :
      i.hom ≫ pullback.fst b c ≫ (e v).left = (d ≫ v.left) ≫ pullback.fst X.X.hom b := by
    rw [← Category.assoc i.hom, hproj]
    simp only [e, baseChangeBasePointsEquiv_left, Category.assoc]
  change baseChangeSectionHom d X' z = baseChangeSectionHom d X' w ↔
    (Over.pullback c).map (e z) = (Over.pullback c).map (e w)
  rw [baseChangeSectionHom_eq_iff, pullback_map_eq_iff, ← cancel_epi i.hom]
  change d ≫ z.left = d ≫ w.left ↔
    i.hom ≫ pullback.fst b c ≫ (e z).left = i.hom ≫ pullback.fst b c ≫ (e w).left
  rw [hrestrict z, hrestrict w]
  constructor
  · intro h
    rw [h]
  · intro h
    apply pullback.hom_ext h
    change (d ≫ z.left) ≫ X'.X.hom = (d ≫ w.left) ≫ X'.X.hom
    simpa only [Category.assoc] using
      congrArg (fun f => d ≫ f) ((Over.w z).trans (Over.w w).symm)

end Reduction

section Models

variable {R K A L : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K] [CommRing A] [IsDomain A] [IsLocalRing A]
  [Field L] [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]
  [IsLocalHom (algebraMap R A)] [Module.Flat R A]
  {G : GroupScheme (Spec (CommRingCat.of K))} (M : IntegralModel R K G)

/-- For a flat local extension `R → A` with `𝔪_R A = 𝔪_A`, the integral points of
the base change to `A` of the level-`n` congruence model of `M` are the level-`n`
congruence subgroup of the base change of `M`. -/
theorem baseChange_congruenceModel_integralPoints
    (h𝔪 : (IsLocalRing.maximalIdeal R).map (algebraMap R A) = IsLocalRing.maximalIdeal A)
    {ϖ : R} (hϖ : Irreducible ϖ) (n : ℕ+) :
    ((M.congruenceModel hϖ (n : ℕ)).baseChange A L).integralPoints =
      (M.baseChange A L).congruenceSubgroupAt n := by
  let b := Spec.algebraMap R A
  let C := M.congruenceModel hϖ (n : ℕ)
  let p := M.congruenceModelHom hϖ (n : ℕ)
  let pA := p.baseChangeCoefficients A L
  let e := baseChangeBasePointsEquiv b M.group
  let eC := baseChangeBasePointsEquiv b C.group
  let : IsAffine (Over.mk b).left := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  let : Flat (Over.mk b).hom := Flat.SpecMap_iff.mpr
    (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have hred (z : (M.baseChange A L).integralSections) :
      (M.baseChange A L).reductionAt n z = 1 ↔
        M.congruenceTestReduction n (Over.mk b) (e z) = 1 := by
    have he : e (1 : (M.baseChange A L).integralSections) = 1 := e.map_one
    rw [← map_one ((M.baseChange A L).reductionAt n),
      ← map_one (M.congruenceTestReduction n (Over.mk b)), ← he]
    exact reductionAt_baseChange_eq_iff h𝔪 n M.group z 1
  have hn (z : (C.baseChange A L).integralSections) :
      e (rationalPoints.map pA.hom z) = eC z ≫ p.hom.hom.hom :=
    baseChangeBasePointsEquiv_comp b p.hom z
  have hg (z : (C.baseChange A L).integralSections) :
      (M.baseChange A L).integralPointMap (rationalPoints.map pA.hom z) =
        (C.baseChange A L).integralPointMap z := by
    rw [pA.integralPointMap_naturality, CategoryTheory.Functor.map_id, rationalPoints.map_apply,
      Grp.id_hom_hom, Category.comp_id]
  ext g
  constructor
  · rintro ⟨z, rfl⟩
    refine ⟨rationalPoints.map pA.hom z, ?_, hg z⟩
    apply (hred _).mpr
    rw [hn]
    apply (M.congruenceModel_lift_iff hϖ n _).mp
    exact ⟨eC z, rfl, by
      intro w hw
      let : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
      rcases n with ⟨_ | k, hk⟩
      · exact (Nat.lt_irrefl _ hk).elim
      · exact Dilatation.affineDilatationHom_injective _ (pow_ne_zero _ hϖ.ne_zero) hw⟩
  · rintro ⟨z, hz, rfl⟩
    have hz' : M.congruenceTestReduction n (Over.mk b) (e z) = 1 :=
      (hred z).mp hz
    obtain ⟨w, hw, -⟩ := (M.congruenceModel_lift_iff hϖ n (e z)).mpr hz'
    have hw' : rationalPoints.map pA.hom (eC.symm w) = z := by
      apply e.injective
      rw [hn, MulEquiv.apply_symm_apply, hw]
    exact ⟨eC.symm w, (hg _).symm.trans (congrArg (M.baseChange A L).integralPointMap hw')⟩

end Models

/-- Kaletha–Prasad, Lemma A.5.13(3) and Remark A.5.14, for a flat local extension
of coefficients preserving the maximal ideal: proof of
`CongruenceModelBaseChangeIntegralPointsStatement`. -/
theorem congruenceModelBaseChangeIntegralPoints :
    CongruenceModelBaseChangeIntegralPointsStatement.{u} := by
  intro R K A L _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ G M h𝔪 ϖ hϖ n
  exact M.baseChange_congruenceModel_integralPoints h𝔪 hϖ n

section Unramified

open Langlands.LocalGalois.Separable

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- Over a nonarchimedean local field `F`, the integral points of the base change
to the maximal unramified extension of the level-`n` congruence model of `M` are
the level-`n` congruence subgroup of the base change of `M`, for every positive
`n`. -/
theorem baseChangeUnramified_congruenceModel_integralPoints
    (M : IntegralModel ↥𝒪[F] F G) {ϖ : 𝒪[F]} (hϖ : Irreducible ϖ) (n : ℕ+) :
    (M.congruenceModel hϖ (n : ℕ)).baseChangeUnramified.integralPoints =
      M.baseChangeUnramified.congruenceSubgroupAt n := by
  let : IsLocalHom (algebraMap ↥𝒪[F] (fixedFieldIntegers F)) :=
    integerToFixedField_isLocalHom F
  let : Module.Flat ↥𝒪[F] (fixedFieldIntegers F) :=
    valuationInteger_flat (ValuativeRel.valuation F) (fixedFieldValuation F)
  apply M.baseChange_congruenceModel_integralPoints
  rw [hϖ.maximalIdeal_eq, Ideal.map_span, Set.image_singleton]
  exact (UnramifiedCompletion.maximalIdeal_before_eq_span_uniformizer F hϖ).symm

end Unramified

end Langlands.GroupScheme.IntegralModel
