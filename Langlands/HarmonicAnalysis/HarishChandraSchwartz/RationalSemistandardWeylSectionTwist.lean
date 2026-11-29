import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionActual
import Langlands.Representation.Plancherel.SameCarrierCoefficientValues
import Langlands.Representation.Plancherel.ActualConjugateLeviRepresentativeTransport
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardPlancherelWeight

/-! # The twist relation of actual semistandard Weyl fiber comparisons -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 650000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylOrbits WeylComparison ActualConjugateLeviCoherence TranslatedCoefficientValue

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {p q : SemistandardSpectralIndex i}
  (m : LeviModel p) (d : CompactData p) (d' : CompactData q)
  (hP : torusCentralizer i ≤ p.levi)
  (n : CompactLift (p := p) (q := q) hP d.compact)
  (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (r' : CocharacterPresentation hG q)
  (hK : d'.compact = d.compact)
  (D : LeviNormalization r.hom (dynamicInducing r π.obj))

set_option hygiene false in
local notation "Ω" => UnitaryOrbitRepresentative m.normCharacters π
set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "K" => d.compact
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "P₀" => sourceParabolic r d
set_option hygiene false in
local notation "P₁" => targetParabolic r r' d d' hP n hK
set_option hygiene false in
local notation "B" A:max => dynamicInducing r (A).val.obj
set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters
  (DynamicOppositeStandardIntertwining.normCharacters χ)
set_option hygiene false in
local notation "pU" => ActualCommonLeviV3.unitaryParameter χ
set_option hygiene false in
local notation "pUg" => ActualCommonLeviV3.unitaryParameter χg
set_option hygiene false in
local notation "pT" => DynamicOppositeStandardIntertwining.parameterTransport χ
set_option hygiene false in
local notation "pTg" => DynamicOppositeStandardIntertwining.parameterTransport χg
set_option hygiene false in
local notation "zg" => ActualConjugateLeviV3.unitaryConjugateParameter χ g
set_option hygiene false in
local notation "eT" => m.unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative m.normCharacters π eT z
set_option hygiene false in
local notation "uz" z:max => unitaryTorusParameter m.normCharacters eT z
set_option hygiene false in
local notation "h₀" => reverseLeviMembership r
set_option hygiene false in
local notation "f₁" => (leviConjugation χ g).symm

/-! ### Torus coordinates as dynamic parameters -/

/-- The dynamic unitary parameter of a torus coordinate of the intrinsic
model: the character of the dynamic Levi read through the identity of points. -/
def dynamicParameter (z : Fin (rationalImageRank m.scheme) → Circle) : Xu :=
  SourceDensity.characterRestrict m r (m.unitaryCoordinates.toMulEquiv.symm z)

/-- The literal Levi character of the dynamic parameter is the intrinsic
torus character after the identity of points. -/
theorem dynamicParameter_apply (z : Fin (rationalImageRank m.scheme) → Circle)
    (x : DynamicOppositeStandardIntertwining.levi χ) :
    (pT (pU (dynamicParameter m r z))).val x =
      (uz z).val (conjugationEquiv 1 (h₀) x) := by
  change (SourceDensity.characterRestrict m r (m.unitaryCoordinates.toMulEquiv.symm z)).val
      ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm x) =
    (m.unitaryCoordinates.toMulEquiv.symm z).val (conjugationEquiv 1 (h₀) x)
  rw [SourceDensity.characterRestrict_apply, ContinuousMulEquiv.apply_symm_apply]
  congr 1
  apply Subtype.ext
  simp [conjugationEquiv_apply]


/-- Multiplying a dynamic parameter by the dynamic parameter of a torus
coordinate multiplies the literal Levi characters by the intrinsic torus
character. -/
theorem dynamicParameter_mul_apply (z : Fin (rationalImageRank m.scheme) → Circle) (s : Xu)
    (x : DynamicOppositeStandardIntertwining.levi χ) :
    (pT (pU s)).val x * (uz z).val (conjugationEquiv 1 (h₀) x) =
      (pT (pU (s * dynamicParameter m r z))).val x := by
  rw [map_mul, map_mul, ← dynamicParameter_apply]
  rfl

/-! ### The base representative and the same-carrier comparisons -/

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
theorem smoothDualClass_twist_eq_self {M : Type u} [Group M] [TopologicalSpace M]
    (α : M →* ℂˣ) (hα : IsOpen (α.ker : Set M)) (h : α = 1)
    (a : SmoothDualClass.{0, u, uV} (k := ℂ) (G := M)) :
    SmoothDualClass.twist α hα a = a := by
  subst h
  exact SmoothDualClass.twist_one _ a

/-- The inducing object itself, as an orbit representative. -/
def baseRepresentative : Ω :=
  ⟨π, 1, smoothDualClass_twist_eq_self _ _ (by rw [map_one]; rfl) _⟩

set_option hygiene false in
local notation "A₀" => baseRepresentative m π
set_option hygiene false in
local notation "c" z:max => dynamicParameter m r z

/-- The source comparison of a twisted representative with the base object at
the shifted dynamic parameter, by the identity of the carrier. -/
def sourceTwistEquiv (z : Fin (rationalImageRank m.scheme) → Circle) (s : Xu) :
    (ActualCommonLeviTensor.twistObject χ (pU s) (B (Az z))).representation.Equiv
      (ActualCommonLeviTensor.twistObject χ (pU (s * c z)) (B (A₀))).representation :=
  conjugateTwistTwistEquiv m.normCharacters
    (DynamicOppositeStandardIntertwining.leviNormCharacters χ) (h₀) π.obj (uz z)
    (pT (pU s)) (pT (pU (s * c z))) (dynamicParameter_mul_apply m r z s)

/-- The target comparison of the conjugated base object at the shifted
parameter with the conjugated twisted representative, by the identity of the
carrier. -/
def targetTwistEquiv (z : Fin (rationalImageRank m.scheme) → Circle) (s : Xu) :
    (ActualCommonLeviTensor.twistObject χg (pUg (zg (s * c z)))
        (conjugateRepresentation χ g (B (A₀)))).representation.Equiv
      (ActualCommonLeviTensor.twistObject χg (pUg (zg s))
        (conjugateRepresentation χ g (B (Az z)))).representation :=
  (pullbackPullbackTwistTwistEquiv (conjugationEquiv 1 (h₀)) (f₁) π.obj (uz z).val.toMonoidHom
    (pTg (pUg (zg s))).val.toMonoidHom (pTg (pUg (zg (s * c z)))).val.toMonoidHom
    (unramifiedCharacter_isOpen_ker _ (uz z)) (unramifiedCharacter_isOpen_ker _ (pTg (pUg (zg s))))
    (unramifiedCharacter_isOpen_ker _ (pTg (pUg (zg (s * c z)))))
    (fun x => by
      have h1 := ActualParabolicUnitaryTranslation.unitaryParameter_conjugation_apply χ g s x
      have h2 := ActualParabolicUnitaryTranslation.unitaryParameter_conjugation_apply χ g
        (s * c z) x
      have h3 := dynamicParameter_mul_apply m r z s ((f₁) x)
      change (pTg (pUg (zg s))).val x * (uz z).val (conjugationEquiv 1 (h₀) ((f₁) x)) =
        (pTg (pUg (zg (s * c z)))).val x
      rw [h1, h2]
      exact h3)).symm

set_option hygiene false in
local notation "Sz" z:max s:max => sourceTwistEquiv m π r z s
set_option hygiene false in
local notation "Tz" z:max s:max => targetTwistEquiv m d hP n π r z s
set_option hygiene false in
local notation "νL" => DynamicOppositeStandardIntertwining.leviNormCharacters χ
set_option hygiene false in
local notation "νLg" => DynamicOppositeStandardIntertwining.leviNormCharacters χg
set_option hygiene false in
local notation "TrS" z:max s:max => representativeTransport χ hG K P₀ s (s * c z) (Sz z s)
set_option hygiene false in
local notation "TrT" z:max s:max =>
  representativeTransport χg hG K P₁ (zg (s * c z)) (zg s) (Tz z s)

/-- The source comparisons have constant compact-chart values. -/
theorem sourceTwist_chartValue_const (z : Fin (rationalImageRank m.scheme) → Circle)
    (s s' : Xu) :
    chartValue (unitaryChart χ hG (B (Az z)) K d.isCompact P₀)
        (fun t => unitaryChart χ hG (B (A₀)) K d.isCompact P₀ (t * c z))
        (fun t => (TrS z t).toLinearMap) s =
      chartValue (unitaryChart χ hG (B (Az z)) K d.isCompact P₀)
        (fun t => unitaryChart χ hG (B (A₀)) K d.isCompact P₀ (t * c z))
        (fun t => (TrS z t).toLinearMap) s' :=
  representativeTransport_chartValue_const χ hG K d.isCompact P₀ id (fun t => t * c z)
    (fun t => Sz z t)
    (fun v => productCompactTwistTensorEquiv νL (pT (pU (1 * c z))) (B (A₀))
      (coefficientTensorCongr (Sz z 1)
        ((productCompactTwistTensorEquiv νL (pT (pU 1)) (B (Az z))).symm v)))
    (fun t v => untwist_congr_eq_untwist_symm νL (B (Az z)) (B (A₀))
        (pT (pU t)) (pT (pU 1)) (pT (pU (t * c z))) (pT (pU (1 * c z)))
        (Sz z t) (Sz z 1) (fun _ => rfl) v) s s'

/-- The target comparisons have constant compact-chart values. -/
theorem targetTwist_chartValue_const (z : Fin (rationalImageRank m.scheme) → Circle)
    (s s' : Xu) :
    chartValue (fun t => unitaryChart χg hG (conjugateRepresentation χ g (B (A₀))) K d.isCompact
          P₁ (zg (t * c z)))
        (fun t => unitaryChart χg hG (conjugateRepresentation χ g (B (Az z))) K d.isCompact P₁
          (zg t))
        (fun t => (TrT z t).toLinearMap) s =
      chartValue (fun t => unitaryChart χg hG (conjugateRepresentation χ g (B (A₀))) K
          d.isCompact P₁ (zg (t * c z)))
        (fun t => unitaryChart χg hG (conjugateRepresentation χ g (B (Az z))) K d.isCompact P₁
          (zg t))
        (fun t => (TrT z t).toLinearMap) s' :=
  representativeTransport_chartValue_const χg hG K d.isCompact P₁ (fun t => zg (t * c z)) zg
    (fun t => Tz z t)
    (fun v => productCompactTwistTensorEquiv νLg (pTg (pUg (zg 1)))
      (conjugateRepresentation χ g (B (Az z)))
      (coefficientTensorCongr (Tz z 1)
        ((productCompactTwistTensorEquiv νLg (pTg (pUg (zg (1 * c z))))
          (conjugateRepresentation χ g (B (A₀)))).symm v)))
    (fun t v => untwist_congr_eq_untwist_symm νLg (conjugateRepresentation χ g (B (A₀)))
        (conjugateRepresentation χ g (B (Az z)))
        (pTg (pUg (zg (t * c z)))) (pTg (pUg (zg (1 * c z)))) (pTg (pUg (zg t)))
        (pTg (pUg (zg 1))) (Tz z t) (Tz z 1) (fun _ => rfl) v) s s'

/-! ### The twist relation in the dynamic presentation of the ambient points -/

set_option hygiene false in
local notation "gD" => (@Subtype.val (RationalPoint F G.X)
  (fun x => @Membership.mem (RationalPoint F G.X)
    (@OpenSubgroup (RationalPoint F G.X) _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace)
    (@SetLike.instMembership _ _ (@OpenSubgroup.instSetLike _ _
      DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace))
    K x) nK)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χgD" => (χ ≫ (G.innerIso gD).hom)
set_option hygiene false in
local notation "zgD" => ActualConjugateLeviV3.unitaryConjugateParameter χ gD

/-- The underlying unitary family of a certified comparison, read with the
point of the compact lift in the dynamic presentation of the ambient points. -/
def dynamicFamily (A : Ω) (U : CertifiedRepresentativeComparison m d d' hP n π r r' hK D A) :
    ActualParabolicUnitaryTranslation.UnitaryComparisonFamily χ gD (B A) K K P₀ P₁ := by
  with_reducible_and_instances exact U.val

set_option hygiene false in
local notation "TrTD" z:max s:max =>
  @representativeTransport _ _ _ _ _ _ _ _ χgD hG K P₁ (conjugateRepresentation χ gD (B (A₀)))
    (conjugateRepresentation χ gD (B (Az z))) (zgD (s * c z)) (zgD s) (Tz z s)

theorem dynamic_twist_relation (z : Fin (rationalImageRank m.scheme) → Circle)
    (U₀ : CertifiedRepresentativeComparison m d d' hP n π r r' hK D (A₀))
    (Uz : CertifiedRepresentativeComparison m d d' hP n π r r' hK D (Az z)) (s : Xu)
    (v : ActualCommonLeviCoherence.fiber χ (B (Az z)) K P₀ s) :
    (TrTD z s) (dynamicFamily m d d' hP n π r r' hK D (A₀) U₀ (s * c z) ((TrS z s) v)) =
      dynamicFamily m d d' hP n π r r' hK D (Az z) Uz s v := by
  unfold dynamicFamily
  have key := actualComparison_representative_transport χ hG K d.isCompact P₀ nK (B (A₀))
    (B (Az z)) P₁ (fun t => t * c z) (fun t => Sz z t) (fun t => Tz z t)
    (representativeNormalization m r π D (A₀))
    (conjugateNormalization (representativeNormalization m r π D (A₀)) g)
    (representativeNormalization m r π D (Az z))
    (conjugateNormalization (representativeNormalization m r π D (Az z)) g)
    (by with_reducible_and_instances exact U₀.val)
    (by with_reducible_and_instances exact Uz.val)
    (by with_reducible_and_instances exact U₀.property)
    (by with_reducible_and_instances exact Uz.property)
    (continuous_id.mul continuous_const)
    (sourceTwist_chartValue_const m d π r z)
    (by with_reducible_and_instances exact targetTwist_chartValue_const m d d' hP n π r r' hK z)
    s v
  exact key

/-- The certified family and its reading with the dynamic presentation of the
ambient point agree pointwise. -/
theorem certifiedUnitaryFamily_apply_eq (A : Ω)
    (U : CertifiedRepresentativeComparison m d d' hP n π r r' hK D A) (s : Xu)
    (v : ActualCommonLeviCoherence.fiber χ (B A) K P₀ s) :
    @Eq _ (certifiedUnitaryFamily m d d' hP n π r r' hK D A U s v)
      (by with_reducible_and_instances exact dynamicFamily m d d' hP n π r r' hK D A U s v) :=
  rfl

/-- The comparison at one of a twisted representative, read through the base
comparison at the shifted dynamic parameter. -/
theorem comparisonAtOne_twist (z : Fin (rationalImageRank m.scheme) → Circle)
    (U₀ : CertifiedRepresentativeComparison m d d' hP n π r r' hK D (A₀))
    (Uz : CertifiedRepresentativeComparison m d d' hP n π r r' hK D (Az z))
    (y : orbitFiber (Az z).val) :
    comparisonAtOne r r' d d' hP n hK (Az z).val.obj
        (certifiedUnitaryFamily m d d' hP n π r r' hK D (Az z) Uz) y =
      targetFiberEquiv r r' d d' hP n (Az z).val.obj
        ((TrTD z 1) (dynamicFamily m d d' hP n π r r' hK D (A₀) U₀ (1 * c z)
          ((TrS z 1) ((sourceFiberEquiv r d (Az z).val.obj).symm y)))) := by
  have h1 : comparisonAtOne r r' d d' hP n hK (Az z).val.obj
        (certifiedUnitaryFamily m d d' hP n π r r' hK D (Az z) Uz) y =
      targetFiberEquiv r r' d d' hP n (Az z).val.obj
        (certifiedUnitaryFamily m d d' hP n π r r' hK D (Az z) Uz 1
          ((sourceFiberEquiv r d (Az z).val.obj).symm y)) := rfl
  have h2 := dynamic_twist_relation m d d' hP n π r r' hK D z U₀ Uz 1
    ((sourceFiberEquiv r d (Az z).val.obj).symm y)
  have h3 := certifiedUnitaryFamily_apply_eq m d d' hP n π r r' hK D (Az z) Uz 1
    ((sourceFiberEquiv r d (Az z).val.obj).symm y)
  have h4 := by with_reducible_and_instances exact h3.trans h2.symm
  refine h1.trans ?_
  with_reducible_and_instances
    exact congrArg (targetFiberEquiv r r' d d' hP n (Az z).val.obj) h4

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
