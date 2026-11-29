import Langlands.GroupScheme.IntegralModel.IntegralPointAutomorphisms
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof
import Langlands.GroupScheme.IntegralModel.UnramifiedIntegralPointAction
import Langlands.AlgebraicGeometry.PointTopology.AffineBaseChangeGeneration
import Langlands.AlgebraicGeometry.PointTopology.AffineProductRingTopologyProof

/-! # Coefficient automorphisms on congruence subgroups of extended models -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.IntegralModel

open Langlands.AlgebraicGeometry.PointTopology
open GaloisPointComparison

section Ideals

variable {A L : Type u} [CommRing A] [IsLocalRing A] [Field L] [Algebra A L]
  {K : Type u} [Field K] [Algebra K L]

/-- A field automorphism preserving the image of a local subring preserves the
image of every power of its maximal ideal. -/
theorem algEquiv_mem_image_maximalIdeal_pow_iff (hinj : Function.Injective (algebraMap A L))
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ x : L, σ x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap A L))
    (n : ℕ) (x : L) :
    σ x ∈ algebraMap A L '' ((IsLocalRing.maximalIdeal A ^ n : Ideal A) : Set A) ↔
      x ∈ algebraMap A L '' ((IsLocalRing.maximalIdeal A ^ n : Ideal A) : Set A) := by
  let T : Subring L := (algebraMap A L).range
  have hT : T.map σ.toRingEquiv.toRingHom = T := by
    ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact (hσ z).mpr hz
    · intro hy
      refine ⟨σ.symm y, ?_, σ.apply_symm_apply y⟩
      have h := hσ (σ.symm y)
      rw [σ.apply_symm_apply] at h
      exact h.mp hy
  let eA : A ≃+* T := RingEquiv.ofBijective (algebraMap A L).rangeRestrict
    ⟨fun a b hab => hinj (congrArg Subtype.val hab), (algebraMap A L).rangeRestrict_surjective⟩
  let eT : T ≃+* T :=
    RingEquiv.trans (RingEquiv.subringMap (s := T) σ.toRingEquiv) (RingEquiv.subringCongr hT)
  let e : A ≃+* A := RingEquiv.trans eA (RingEquiv.trans eT eA.symm)
  have he (a : A) : algebraMap A L (e a) = σ (algebraMap A L a) := by
    have h := congrArg Subtype.val (eA.apply_symm_apply (eT (eA a)))
    exact h
  have hm : Ideal.map e (IsLocalRing.maximalIdeal A) = IsLocalRing.maximalIdeal A := by
    ext y
    rw [Ideal.mem_map_of_equiv]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hz ⊢
      exact fun h => hz ((isUnit_map_iff e z).mp h)
    · intro hy
      refine ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hy ⊢
      intro h
      apply hy
      have := (isUnit_map_iff e (e.symm y)).mpr h
      rwa [e.apply_symm_apply] at this
  have hmn : Ideal.map e (IsLocalRing.maximalIdeal A ^ n) = IsLocalRing.maximalIdeal A ^ n := by
    rw [Ideal.map_pow, hm]
  constructor
  · rintro ⟨z, hz, hzx⟩
    have hz' : z ∈ Ideal.map e (IsLocalRing.maximalIdeal A ^ n) := by rw [hmn]; exact hz
    obtain ⟨w, hw, rfl⟩ := (Ideal.mem_map_of_equiv e z).mp hz'
    refine ⟨w, hw, σ.injective ?_⟩
    rw [← he]
    exact hzx
  · rintro ⟨z, hz, rfl⟩
    refine ⟨e z, ?_, he z⟩
    rw [← hmn]
    exact Ideal.mem_map_of_mem e hz

end Ideals

section Coordinates

variable {R : Type u} [CommRing R]

private theorem affineCoordinateValue {S : Type u} [CommRing S] [Algebra R S]
    (X : Over (Spec (CommRingCat.of R))) [IsAffine X.left]
    (p : RingPoint R X S) (a : AffineCoordinateRing R X) :
    affineSchemePointEquiv R X S p a =
      (p.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom).hom a := by
  have h : Spec.preimage (p.left ≫ X.left.isoSpec.hom) =
      p.left.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of S)).hom := by
    apply Spec.map_injective
    rw [Spec.map_preimage, Spec.map_comp, ← Scheme.isoSpec_Spec_hom]
    exact (Scheme.isoSpec_hom_naturality p.left).symm
  exact congrArg (fun f => f.hom a) h

/-- The coordinates of a point after forgetting a base change are the coordinates
of the base-changed point on the pulled-back regular functions. -/
theorem affineSchemePointEquiv_ringPointBaseChangeEquiv_symm
    (D S : Type u) [CommRing D] [CommRing S] [Algebra R D] [Algebra D S] [Algebra R S]
    [IsScalarTower R D S]
    (X : Over (Spec (CommRingCat.of R))) [IsAffine X.left]
    [IsAffine (ringBaseChange R D X).left]
    (q : RingPoint D (ringBaseChange R D X) S) (a : AffineCoordinateRing R X) :
    affineSchemePointEquiv R X S ((ringPointBaseChangeEquiv R D S X).symm q) a =
      affineSchemePointEquiv D (ringBaseChange R D X) S q
        ((pullback.fst X.hom (Spec.algebraMap R D)).appTop.hom a) := by
  rw [affineCoordinateValue, affineCoordinateValue, ringPointBaseChangeEquiv_symm_left,
    Scheme.Hom.comp_appTop]
  rfl

end Coordinates

section BaseChange

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))}
  (M : IntegralModel R K G)
  (A L : Type u) [CommRing A] [IsDomain A] [Field L]
  [Algebra R A] [Algebra A L] [IsFractionRing A L]
  [Algebra K L] [Algebra R L] [IsScalarTower R A L] [IsScalarTower R K L]

private instance modelAffine : IsAffine M.group.X.left :=
  isAffine_of_isAffineHom M.group.X.hom

private instance baseChangeModelAffine : IsAffine (ringBaseChange R A M.group.X).left := by
  change IsAffine (pullback M.group.X.hom (Spec.algebraMap R A))
  infer_instance

/-- Pull an original-model regular function back to the extended model. -/
def baseChangeCoordinate :
    AffineCoordinateRing R M.group.X →+* AffineCoordinateRing A (M.baseChange A L).group.X :=
  (pullback.fst M.group.X.hom (Spec.algebraMap R A)).appTop.hom

/-- The pulled-back original coordinates generate the extended coordinate algebra. -/
theorem adjoin_range_baseChangeCoordinate :
    Algebra.adjoin A (Set.range (M.baseChangeCoordinate A L)) = ⊤ :=
  adjoin_range_baseChange_fst_eq_top R A M.group.X

/-- Coordinates of the extended sections on pulled-back original coordinates. -/
theorem baseChange_integralCoordinateAlgHom [IsLocalRing A]
    (s : (M.baseChange A L).integralSections) (a : AffineCoordinateRing R M.group.X) :
    (M.baseChange A L).integralCoordinateAlgHom s (M.baseChangeCoordinate A L a) =
      affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L s) a := by
  change _ = affineSchemePointEquiv R M.group.X A ((ringPointBaseChangeEquiv R A A M.group.X).symm
    (rationalPointEquiv A (ringBaseChange R A M.group.X) s)) a
  rw [affineSchemePointEquiv_ringPointBaseChangeEquiv_symm]
  rfl

/-- An extended section reduces to the identity modulo a power of the maximal
ideal exactly when its original-model coordinates are congruent to those of the
identity section. -/
theorem baseChange_reductionAt_eq_one_iff [IsLocalRing A] (n : ℕ+)
    (s : (M.baseChange A L).integralSections) :
    (M.baseChange A L).reductionAt n s = 1 ↔
      ∀ a : AffineCoordinateRing R M.group.X,
        affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L s) a -
            affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L 1) a ∈
          IsLocalRing.maximalIdeal A ^ (n : ℕ) := by
  rw [← map_one ((M.baseChange A L).reductionAt n),
    reductionAt_eq_iff_integralCoordinates]
  constructor
  · intro h a
    rw [← baseChange_integralCoordinateAlgHom, ← baseChange_integralCoordinateAlgHom]
    exact h _
  · intro h b
    let I : Ideal A := IsLocalRing.maximalIdeal A ^ (n : ℕ)
    have hfg : (Ideal.Quotient.mkₐ A I).comp ((M.baseChange A L).integralCoordinateAlgHom s) =
        (Ideal.Quotient.mkₐ A I).comp ((M.baseChange A L).integralCoordinateAlgHom 1) := by
      apply AlgHom.ext_of_adjoin_eq_top (M.adjoin_range_baseChangeCoordinate A L)
      rintro _ ⟨a, rfl⟩
      simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
      rw [Ideal.Quotient.mk_eq_mk_iff_sub_mem, baseChange_integralCoordinateAlgHom,
        baseChange_integralCoordinateAlgHom]
      exact h a
    have hb := congrArg (fun f => f b) hfg
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk] at hb
    exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hb

/-- The original-model coordinates of an extended section, viewed in the
extended field, are the generic coordinates of its coefficient point. -/
theorem algebraMap_baseChangeSectionsEquiv_coordinate
    (s : (M.baseChange A L).integralSections) (a : AffineCoordinateRing R M.group.X) :
    algebraMap A L (affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L s) a) =
      G.affinePointEvaluation (CommAlgCat.of K L)
        ((M.baseChange A L).coefficientPointMap K L s) (M.genericCoordinate a) := by
  rw [← genericModelPointEquiv_evaluation, genericModelPointEquiv_coefficientPointMap,
    affineSchemePointEquiv_changeRing]
  rfl

/-- Membership in a congruence subgroup of the extended model, tested on the
original model's generic coordinates. -/
theorem mem_baseChange_congruenceSubgroupAt_iff [IsLocalRing A] (n : ℕ+)
    (g : rationalPoints (baseChanged K L G)) :
    g ∈ (M.baseChange A L).congruenceSubgroupAt n ↔
      g ∈ (M.baseChange A L).integralPoints ∧
        ∀ a : AffineCoordinateRing R M.group.X,
          G.affinePointEvaluation (CommAlgCat.of K L) (baseChangeCoeffEquiv K L G g)
                (M.genericCoordinate a) -
              G.affinePointEvaluation (CommAlgCat.of K L) 1 (M.genericCoordinate a) ∈
            algebraMap A L '' ((IsLocalRing.maximalIdeal A ^ (n : ℕ) : Ideal A) : Set A) := by
  constructor
  · rintro ⟨s, hs, rfl⟩
    refine ⟨⟨s, rfl⟩, fun a => ?_⟩
    refine ⟨_, (M.baseChange_reductionAt_eq_one_iff A L n s).mp hs a, ?_⟩
    rw [map_sub, algebraMap_baseChangeSectionsEquiv_coordinate,
      algebraMap_baseChangeSectionsEquiv_coordinate, map_one]
    rfl
  · rintro ⟨⟨s, rfl⟩, h⟩
    refine ⟨s, (M.baseChange_reductionAt_eq_one_iff A L n s).mpr fun a => ?_, rfl⟩
    obtain ⟨y, hy, hxy⟩ := h a
    have hyx : y = affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L s) a -
        affineSchemePointEquiv R M.group.X A (M.baseChangeSectionsEquiv A L 1) a := by
      apply IsFractionRing.injective A L
      rw [hxy, map_sub, algebraMap_baseChangeSectionsEquiv_coordinate,
        algebraMap_baseChangeSectionsEquiv_coordinate, map_one]
      rfl
    rw [← hyx]
    exact hy

/-- A coefficient automorphism preserving the extended coefficient ring
preserves and reflects every congruence subgroup of the extended model. -/
theorem rationalConjugate_mem_baseChange_congruenceSubgroupAt_iff [IsLocalRing A] (n : ℕ+)
    (σ : L ≃ₐ[K] L)
    (hσ : ∀ x : L,
      σ x ∈ Set.range (algebraMap A L) ↔ x ∈ Set.range (algebraMap A L))
    (g : rationalPoints (baseChanged K L G)) :
    rationalConjugate K L G σ g ∈ (M.baseChange A L).congruenceSubgroupAt n ↔
      g ∈ (M.baseChange A L).congruenceSubgroupAt n := by
  rw [M.mem_baseChange_congruenceSubgroupAt_iff A L n,
    M.mem_baseChange_congruenceSubgroupAt_iff A L n,
    M.mem_baseChange_integralPoints_rationalConjugate_iff A L σ hσ]
  apply and_congr_right'
  apply forall_congr'
  intro a
  rw [baseChangeCoeffEquiv_rationalConjugate]
  have h1 : G.affinePointEvaluation (CommAlgCat.of K L) 1 (M.genericCoordinate a) =
      σ (G.affinePointEvaluation (CommAlgCat.of K L) 1 (M.genericCoordinate a)) := by
    have h := G.affinePointEvaluation_map (CommAlgCat.ofHom σ.toAlgHom) 1 (M.genericCoordinate a)
    change G.affinePointEvaluation (CommAlgCat.of K L) (GaloisPoint.conjugate K L G σ 1) _ = _ at h
    rw [map_one] at h
    exact h
  change G.affinePointEvaluation (CommAlgCat.of K L)
      (G.affinePointMap (CommAlgCat.ofHom σ.toAlgHom) (baseChangeCoeffEquiv K L G g))
        (M.genericCoordinate a) - _ ∈ _ ↔ _
  rw [G.affinePointEvaluation_map]
  change σ (G.affinePointEvaluation (CommAlgCat.of K L) (baseChangeCoeffEquiv K L G g)
    (M.genericCoordinate a)) - _ ∈ _ ↔ _
  conv_lhs => rw [h1, ← map_sub]
  exact algEquiv_mem_image_maximalIdeal_pow_iff (IsFractionRing.injective A L) σ hσ _ _

end BaseChange

section Unramified

open scoped ValuativeRel
open Langlands.LocalGalois.Separable Langlands.Geometry.Building

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F G)

private local instance : Algebra ↥𝒪[F] (fixedFieldIntegers F) :=
  Valuation.HasExtension.instAlgebraInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

private local instance : IsScalarTower ↥𝒪[F] (fixedFieldIntegers F) (inertiaFixedField F) :=
  Valuation.HasExtension.instIsScalarTowerInteger
    (vR := ValuativeRel.valuation F) (vA := fixedFieldValuation F)

/-- Every base-field automorphism of the inertia fixed field preserves and
reflects each congruence subgroup of the unramified base change of a model. -/
theorem rationalConjugate_mem_baseChangeUnramified_congruenceSubgroupAt_iff (n : ℕ+)
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (g : rationalPoints (baseChanged F (inertiaFixedField F) G)) :
    rationalConjugate F (inertiaFixedField F) G σ g ∈
        M.baseChangeUnramified.congruenceSubgroupAt n ↔
      g ∈ M.baseChangeUnramified.congruenceSubgroupAt n :=
  M.rationalConjugate_mem_baseChange_congruenceSubgroupAt_iff
    (fixedFieldIntegers F) (inertiaFixedField F) n σ (unramifiedIntegerRange_conjugate_iff σ) g

/-- The level-one case: the first congruence subgroup of the unramified base
change is stable under the coefficient Galois group. -/
theorem rationalConjugate_mem_baseChangeUnramified_congruenceSubgroup_iff
    (σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F)
    (g : rationalPoints (baseChanged F (inertiaFixedField F) G)) :
    rationalConjugate F (inertiaFixedField F) G σ g ∈
        M.baseChangeUnramified.congruenceSubgroup ↔
      g ∈ M.baseChangeUnramified.congruenceSubgroup := by
  rw [← congruenceSubgroupAt_one]
  exact M.rationalConjugate_mem_baseChangeUnramified_congruenceSubgroupAt_iff 1 σ g

end Unramified

end Langlands.GroupScheme.IntegralModel
