import Langlands.Shimura.Unitary.DivisionAdelicInvolutionRational
import Langlands.TraceFormula.AdelicGroupAutomorphism
import Langlands.GroupScheme.Reductive.WeilFactorUniquenessReduction
import Langlands.GroupScheme.IntegralModel.Multiplicative
import Langlands.Global.HeckeNormPowerGaloisInvariance

/-! # Clozel's involution on the norm-one adelic quotient -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 2048
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry MeasureTheory NumberField
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.AdelicGroupPoints
open Langlands.GroupScheme Langlands.QuotientIntegration
open scoped CategoryTheory.MonObj NNReal

namespace Langlands.Shimura.HarrisClozel

variable {E₀ E A : Type} [Field E₀] [NumberField E₀] [IsTotallyReal E₀]
  [Field E] [NumberField E] [IsTotallyComplex E]
  [Algebra E₀ E] [Algebra.IsQuadraticExtension E₀ E]
  [Ring A] [Algebra E₀ A] [Algebra E A] [IsScalarTower E₀ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E₀ E A n) [FiniteDimensional E A]

local notation "Gd" => divisionGroup (E := E) (A := A)
local notation "GmE" =>
  ((GroupScheme.Gm (Spec (CommRingCat.of E))).toGrp : GroupScheme (Spec (CommRingCat.of E)))
local notation "c" => cmConjugation E₀ E
local notation "conjAlg" => WeilFactor.resAlpha c

omit [NumberField E₀] [IsScalarTower E₀ E A] [FiniteDimensional E A] in
private theorem coefficientTwist_compatible (R : CommAlgCat (CommRingCat.of E)) :
    @FiniteAlgebraUnits.SemilinearInvolution.IsConjCompatible E A _ _ _
      (semilinearInvolution D) R ((conjAlg).obj R) _ _
      (CommAlgCat.algebra R) (CommAlgCat.algebra ((conjAlg).obj R))
      (RingEquiv.refl R).toRingHom := by
  intro a
  change algebraMap E R a = algebraMap E R (c (c a))
  rw [cmConjugation_involutive]

private def coefficientTwist (R : CommAlgCat (CommRingCat.of E)) :
    (Gd).affinePoints R ≃* (Gd).affinePoints ((conjAlg).obj R) :=
  @FiniteAlgebraUnits.SemilinearInvolution.pointsEquiv E A _ _ _ (semilinearInvolution D)
    R ((conjAlg).obj R) _ _ (CommAlgCat.algebra R) (CommAlgCat.algebra ((conjAlg).obj R))
    _ (Module.finBasis E A)
    (RingEquiv.refl R : R ≃+* (conjAlg).obj R) (coefficientTwist_compatible D R)

omit [NumberField E₀] [IsScalarTower E₀ E A] in
private theorem coefficientTwist_naturality {R S : CommAlgCat (CommRingCat.of E)}
    (a : R ⟶ S) (x : (Gd).affinePoints R) :
    (Gd).affinePointMap ((conjAlg).map a) (coefficientTwist D R x) =
      coefficientTwist D S ((Gd).affinePointMap a x) :=
  @FiniteAlgebraUnits.SemilinearInvolution.affinePointMap_pointsEquiv E A _ _ _
    (semilinearInvolution D) R ((conjAlg).obj R) _ _
    (CommAlgCat.algebra R) (CommAlgCat.algebra ((conjAlg).obj R))
    _ (Module.finBasis E A) S ((conjAlg).obj S) _ _
    (CommAlgCat.algebra S) (CommAlgCat.algebra ((conjAlg).obj S))
    (RingEquiv.refl R) (coefficientTwist_compatible D R)
    (RingEquiv.refl S) (coefficientTwist_compatible D S)
    a.hom ((conjAlg).map a).hom (fun _ => rfl) x

private def twistedCharacterPoints (χ : AlgebraicCharacter E Gd)
    (R : CommAlgCat (CommRingCat.of E)) : (Gd).affinePoints R →* GroupScheme.affinePoints GmE R :=
  (GroupScheme.Gm.affineUnitsEquiv (CommRingCat.of E) R).symm.toMonoidHom.comp
    ((characterUnits E Gd χ ((conjAlg).obj R)).comp (coefficientTwist D R).toMonoidHom)

private def twistedCharacterTransformation (χ : AlgebraicCharacter E Gd) :
    (Gd).affinePointFunctor ⟶ GroupScheme.affinePointFunctor GmE where
  app R := GrpCat.ofHom (twistedCharacterPoints D χ R)
  naturality R S a := by
    apply GrpCat.ext
    intro x
    change twistedCharacterPoints D χ S ((Gd).affinePointMap a x) =
      GroupScheme.affinePointMap GmE a (twistedCharacterPoints D χ R x)
    apply (GroupScheme.Gm.affineUnitsEquiv (CommRingCat.of E) S).injective
    apply Units.ext
    have h := congrArg (fun u : ((conjAlg).obj S)ˣ => (u : S))
      (characterUnits_naturality E Gd χ ((conjAlg).map a) (coefficientTwist D R x))
    simp only [twistedCharacterPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.apply_symm_apply, GroupScheme.Gm.affineUnitsEquiv_naturality,
      ← coefficientTwist_naturality D a x, Units.coe_map]
    exact h.trans (by rfl)

private instance : IsAffine (GmE).X.left :=
  haveI : IsAffineHom (GroupScheme.Gm (Spec (CommRingCat.of E))).X.hom :=
    isAffineHom_gm _
  isAffine_of_isAffineHom (GroupScheme.Gm (Spec (CommRingCat.of E))).X.hom

/-- The algebraic character obtained by applying the semilinear inverse involution to the
unit point and conjugating the scalar structure back. -/
def divisionTwistedCharacter (χ : AlgebraicCharacter E Gd) : AlgebraicCharacter E Gd :=
  AffinePointComparison.map (twistedCharacterTransformation D χ)

omit [NumberField E₀] [IsScalarTower E₀ E A] in
private theorem characterUnits_divisionTwistedCharacter (χ : AlgebraicCharacter E Gd)
    (R : CommAlgCat (CommRingCat.of E)) (x : (Gd).affinePoints R) :
    characterUnits E Gd (divisionTwistedCharacter D χ) R x =
      characterUnits E Gd χ ((conjAlg).obj R) (coefficientTwist D R x) := by
  change GroupScheme.Gm.affineUnitsEquiv (CommRingCat.of E) R
    (x ≫ (AffinePointComparison.map (twistedCharacterTransformation D χ)).hom.hom) = _
  rw [AffinePointComparison.map_points]
  exact (GroupScheme.Gm.affineUnitsEquiv (CommRingCat.of E) R).apply_symm_apply _

variable [Algebra E₀ (Adeles E)] [IsScalarTower E₀ E (Adeles E)]

local notation "Ad" => CommAlgCat.of (CommRingCat.of E) (Adeles E)

private def untwistAdeles : (conjAlg).obj Ad ⟶ Ad :=
  ConcreteCategory.ofHom (C := CommAlgCat (CommRingCat.of E))
    (@AlgHom.mk E ((conjAlg).obj Ad) Ad _ _ _
      (CommAlgCat.algebra ((conjAlg).obj Ad)) (CommAlgCat.algebra Ad)
      (adelesConj E₀ E).toRingHom (fun a => by
        change adelesConj E₀ E (algebraMap E (Adeles E) (c a)) = algebraMap E (Adeles E) a
        rw [adeleEquiv_diagonal (c).toRingEquiv (c a)]
        change algebraMap E (Adeles E) (c (c a)) = algebraMap E (Adeles E) a
        rw [cmConjugation_involutive]))

private theorem divisionAdelicInvolution_eq_coefficientTwist (x : AdelicGroupPoints E Gd) :
    divisionAdelicInvolution D x =
      (Gd).affinePointMap (untwistAdeles (E₀ := E₀) (E := E)) (coefficientTwist D Ad x) := by
  rw [divisionAdelicInvolution_eq]
  have h := @FiniteAlgebraUnits.SemilinearInvolution.affinePointMap_pointsEquiv E A _ _ _
    (semilinearInvolution D) Ad ((conjAlg).obj Ad) _ _
    (CommAlgCat.algebra Ad) (CommAlgCat.algebra ((conjAlg).obj Ad))
    _ (Module.finBasis E A) Ad Ad _ _ (CommAlgCat.algebra Ad) (CommAlgCat.algebra Ad)
    (RingEquiv.refl (Adeles E)) (coefficientTwist_compatible D Ad)
    (adelesConj E₀ E) (isConjCompatible_adelesConj D)
    (AlgHom.id E (Adeles E)) (untwistAdeles (E₀ := E₀) (E := E)).hom (fun _ => rfl) x
  change (Gd).affinePointMap (untwistAdeles (E₀ := E₀) (E := E)) (coefficientTwist D Ad x) =
    (semilinearInvolution D).pointsEquiv (Module.finBasis E A) (adelesConj E₀ E)
      (isConjCompatible_adelesConj D) ((Gd).affinePointMap (𝟙 Ad) x) at h
  rw [GroupScheme.affinePointMap_id, MonoidHom.id_apply] at h
  exact h.symm

/-- On the adelic group, the character norm after Clozel's involution is the character
norm of the corresponding twisted algebraic character. -/
theorem divisionAdelicInvolution_characterNorm (χ : AlgebraicCharacter E Gd)
    (x : AdelicGroupPoints E Gd) :
    characterNorm E Gd χ (divisionAdelicInvolution D x) =
      characterNorm E Gd (divisionTwistedCharacter D χ) x := by
  change IdeleAbsoluteValue.full E (characterUnits E Gd χ Ad (divisionAdelicInvolution D x)) =
    IdeleAbsoluteValue.full E (characterUnits E Gd (divisionTwistedCharacter D χ) Ad x)
  rw [divisionAdelicInvolution_eq_coefficientTwist, characterUnits_naturality,
    characterUnits_divisionTwistedCharacter]
  let u := characterUnits E Gd χ ((conjAlg).obj Ad) (coefficientTwist D Ad x)
  trans IdeleAbsoluteValue.full E (ideleEquiv (c).toRingEquiv u)
  · apply congrArg (IdeleAbsoluteValue.full E)
    apply Units.ext
    change adelesConj E₀ E (u : Adeles E) = (ideleEquiv (c).toRingEquiv u : Adeles E)
    exact (ideleEquiv_val (c).toRingEquiv u).symm
  · exact full_ideleEquiv_algEquiv c u

/-- Clozel's involution preserves the actual simultaneous kernel of the adelic character
norms. -/
theorem divisionAdelicInvolution_mem_normOneSubgroup_iff (x : AdelicGroupPoints E Gd) :
    divisionAdelicInvolution D x ∈ normOneSubgroup E Gd ↔ x ∈ normOneSubgroup E Gd := by
  have forward (y : AdelicGroupPoints E Gd) (hy : y ∈ normOneSubgroup E Gd) :
      divisionAdelicInvolution D y ∈ normOneSubgroup E Gd := by
    rw [mem_normOneSubgroup] at hy ⊢
    intro χ
    rw [divisionAdelicInvolution_characterNorm]
    exact hy _
  exact ⟨fun h => divisionAdelicInvolution_involutive D x ▸ forward _ h, forward x⟩

/-- Clozel's involution restricted to the norm-one adelic group. -/
def divisionNormOneInvolution : normOneSubgroup E Gd ≃ₜ* normOneSubgroup E Gd :=
  subgroupAutomorphism (normOneSubgroup E Gd) (divisionAdelicInvolutionContinuous D)
    (divisionAdelicInvolution_mem_normOneSubgroup_iff D)

@[simp] theorem divisionNormOneInvolution_val (x : normOneSubgroup E Gd) :
    (divisionNormOneInvolution D x : AdelicGroupPoints E Gd) = divisionAdelicInvolution D x := rfl

/-- The restriction is an involution. -/
theorem divisionNormOneInvolution_involutive (x : normOneSubgroup E Gd) :
    divisionNormOneInvolution D (divisionNormOneInvolution D x) = x :=
  Subtype.ext (divisionAdelicInvolution_involutive D x.val)

/-- The norm-one involution preserves its rational subgroup. -/
theorem divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff (x : normOneSubgroup E Gd) :
    divisionNormOneInvolution D x ∈ rationalNormOneSubgroup E Gd ↔
      x ∈ rationalNormOneSubgroup E Gd := by
  have forward (y : normOneSubgroup E Gd) (hy : y ∈ rationalNormOneSubgroup E Gd) :
      divisionNormOneInvolution D y ∈ rationalNormOneSubgroup E Gd := by
    obtain ⟨z, rfl⟩ := hy
    refine ⟨_, Subtype.ext (divisionAdelicInvolution_rational D z).symm⟩
  exact ⟨fun h => divisionNormOneInvolution_involutive D x ▸ forward _ h, forward x⟩

/-- The homeomorphism of the norm-one rational quotient induced by Clozel's involution. -/
def divisionNormOneQuotientInvolution : NormOneRationalQuotient E Gd ≃ₜ
    NormOneRationalQuotient E Gd :=
  quotientAutomorphism (rationalNormOneSubgroup E Gd) (divisionNormOneInvolution D)
    (divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D)

set_option synthInstance.maxHeartbeats 100000 in
/-- The norm-one quotient measure is invariant under Clozel's involution. -/
theorem measurePreserving_divisionNormOneQuotientInvolution
    [(Measure.haar : Measure (normOneSubgroup E Gd)).IsMulRightInvariant] :
    MeasurePreserving (divisionNormOneQuotientInvolution D)
      (normOneRationalQuotientHaarMeasure E Gd) (normOneRationalQuotientHaarMeasure E Gd) := by
  let Γ := rationalNormOneSubgroup E Gd
  let θ := divisionNormOneInvolution D
  have hθΓ := divisionNormOneInvolution_mem_rationalNormOneSubgroup_iff D
  have := PositiveRealTorus.rationalNormOneSubgroup_count_isHaarMeasure E Gd
  have hΓ := Γ.isClosed_of_isDiscrete (isDiscrete_rationalNormOneSubgroup E Gd)
  let : LocallyCompactSpace Γ := hΓ.locallyCompactSpace
  let : DiscreteTopology Γ := SetLike.isDiscrete_iff_discreteTopology.mp
    (isDiscrete_rationalNormOneSubgroup E Gd)
  have hG : mulEquivHaarChar θ = 1 :=
    mulEquivHaarChar_eq_one_of_iterate θ (by decide : (2 : ℕ) ≠ 0)
      (divisionNormOneInvolution_involutive D)
  have hΓscale : mulEquivHaarChar (subgroupAutomorphism Γ θ hθΓ) = 1 := by
    refine mulEquivHaarChar_eq_one_of_iterate _ (by decide : (2 : ℕ) ≠ 0) fun x => ?_
    exact Subtype.ext (divisionNormOneInvolution_involutive D x.val)
  refine ⟨(divisionNormOneQuotientInvolution D).continuous.measurable, ?_⟩
  have h := (normOneRationalQuotientHaarMeasure_isCompatible E Gd).map_quotientAutomorphism
    Γ hΓ θ hθΓ
  rwa [hG, hΓscale, div_one, ENNReal.coe_one, one_smul] at h

/-- Invariance for the inverse homeomorphism acting by pullback on `L²`. -/
theorem measurePreserving_divisionNormOneQuotientInvolution_symm
    [(Measure.haar : Measure (normOneSubgroup E Gd)).IsMulRightInvariant] :
    MeasurePreserving (divisionNormOneQuotientInvolution D).symm
      (normOneRationalQuotientHaarMeasure E Gd) (normOneRationalQuotientHaarMeasure E Gd) :=
  (measurePreserving_divisionNormOneQuotientInvolution D).symm
    (divisionNormOneQuotientInvolution D).toMeasurableEquiv

end Langlands.Shimura.HarrisClozel
