import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviLiteralWeakLength
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardComparisonDataAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicNormalization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylParameter
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionStatement
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOrbitDensitySymmetry
import Langlands.Representation.Plancherel.DynamicOppositePairScalar
import Langlands.Representation.Plancherel.RegularSquareIntegrableJacquetMultiplicityReduction

/-! # Literal and dynamic normalized inductions of semistandard twists -/

noncomputable section

set_option maxRecDepth 4096

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Aubert.General Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard

open Aubert.General.RepresentedParabolic
open DynamicOppositeStandardIntertwining (normCharacters leviNormCharacters parameterTransport)
open ActualCommonLeviTensor (twistObject)
open ActualCommonLeviV3 (unitaryParameter)

attribute [local instance]
  rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G} {p : SemistandardSpectralIndex i}
  (r : CocharacterPresentation hG p)

set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "D" => DynamicOppositeStandardIntertwining.decomposition χ
set_option hygiene false in
local notation "U" => DynamicOppositeStandardIntertwining.radical_isClosed χ

private theorem subgroupCongrContinuous_symm_coe {X : Type*} [Group X] [TopologicalSpace X]
    {H K : Subgroup X} (h : H = K) (x : K) :
    (((subgroupCongrContinuous h).symm x : H) : X) = x :=
  rfl

private def pullbackEquivOfEq {M N : Type u} [Group M] [TopologicalSpace M] [Group N]
    [TopologicalSpace N] {f g : N ≃ₜ* M} (h : f = g) (A : SmoothRep.{0, u, uV} ℂ M) :
    (SmoothRep.pullback f A).representation.Equiv (SmoothRep.pullback g A).representation := by
  subst h
  exact Representation.Equiv.refl _

set_option maxHeartbeats 2400000 in
/-- A cocharacter presentation identifies normalized induction from the
literal semistandard parabolic with normalized induction from its dynamic
point subgroups. -/
def CocharacterPresentation.normalizedInductionEquivDynamic (A : SmoothRep.{0, u, uV} ℂ (levi p)) :
    ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj A).representation.Equiv
    ((normalizedInductionFunctor D U).obj (SmoothRep.pullback r.literalLeviHomeomorph
      A)).representation := by
  let eP : parabolic p = DynamicOppositeStandardIntertwining.parabolic χ :=
    (congrArg SubgroupFunctor.rationalPointSubgroup r.parabolic_eq).symm
  let eM : levi p = DynamicOppositeStandardIntertwining.levi χ :=
    (congrArg SubgroupFunctor.rationalPointSubgroup r.levi_eq).symm
  let eU : radical p = DynamicOppositeStandardIntertwining.radical χ :=
    (congrArg SubgroupFunctor.rationalPointSubgroup r.radical_eq).symm
  let E := normalizedInductionSubgroupCongrEquiv (decomposition p) (isClosed_radical p)
    D U eP eM eU A
  have hf : (subgroupCongrContinuous eM).symm = r.literalLeviHomeomorph := by
    apply ContinuousMulEquiv.ext
    intro x
    apply Subtype.ext
    exact (subgroupCongrContinuous_symm_coe eM x).trans (r.literalLeviHomeomorph_coe x).symm
  exact E.trans (normalizedInductionEquivOfEquiv D U (pullbackEquivOfEq hf A))

variable (m : LeviModel p) (A : SmoothRep.{0, u, uV} ℂ (levi p))
  (z : unitaryUnramifiedCharacters m.normCharacters)

set_option hygiene false in
local notation "z₀" => unitaryUnramifiedInclusion m.normCharacters z
set_option hygiene false in
local notation "z₁" => unitaryParameter χ (SourceDensity.characterRestrict m r z)

/-- The source restriction is the inverse of the canonical comparison of
the dynamic and literal parameter tori. -/
theorem CocharacterPresentation.characterRestrict_eq_dynamicCharacterEquiv_symm :
    SourceDensity.characterRestrict m r z =
      (WeylComparison.dynamicCharacterEquiv χ r.levi_eq m).symm z := by
  let e := WeylComparison.dynamicCharacterEquiv χ r.levi_eq m
  apply e.injective
  rw [ContinuousMulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  rw [WeylComparison.dynamicCharacterEquiv_apply]
  let y := WeylComparison.dynamicLeviPullback χ r.levi_eq x
  change (SourceDensity.characterRestrict m r z).val
    ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm y) = z.val x
  rw [SourceDensity.characterRestrict_apply, ContinuousMulEquiv.apply_symm_apply]
  apply congrArg z.val
  apply Subtype.ext
  simp [y, WeylComparison.dynamicLeviPullback, conjugationEquiv_apply]

/-- The restricted parameter evaluates by the literal character at the
same Levi point. -/
theorem CocharacterPresentation.parameterTransport_characterRestrict_apply
    (x : DynamicOppositeStandardIntertwining.levi χ) :
    (parameterTransport χ z₁).val x = z.val (r.literalLeviHomeomorph x) := by
  change (SourceDensity.characterRestrict m r z).val
    ((DynamicOppositeStandardIntertwining.parameterHomeomorph χ).symm x) = _
  rw [SourceDensity.characterRestrict_apply, ContinuousMulEquiv.apply_symm_apply]

set_option maxHeartbeats 2200000 in
/-- Restriction of the unitary character commutes with the literal pullback
on the inducing carrier. -/
def CocharacterPresentation.twistInducingEquivDynamic :
    (SmoothRep.pullback r.literalLeviHomeomorph
      (A.twist (z₀).val.toMonoidHom (unramifiedCharacter_isOpen_ker m.normCharacters z₀))
      ).representation.Equiv
    (twistObject χ z₁ (SmoothRep.pullback r.literalLeviHomeomorph A)).representation := by
  let E := twistEquivPullback r.literalLeviHomeomorph (B := A)
    (C := A.twist (z₀).val.toMonoidHom (unramifiedCharacter_isOpen_ker m.normCharacters z₀))
    (unramifiedCharacter_isOpen_ker m.normCharacters z₀)
    (unramifiedCharacter_isOpen_ker (leviNormCharacters χ) (parameterTransport χ z₁))
    (r.parameterTransport_characterRestrict_apply m z)
    (Representation.Equiv.refl _)
  exact E.symm

/-- Restriction of the unitary character identifies the two normalized
inductions of the twist on the same inducing carrier. -/
def CocharacterPresentation.normalizedInductionTwistEquivDynamic :
    ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
      (A.twist (z₀).val.toMonoidHom (unramifiedCharacter_isOpen_ker m.normCharacters z₀))
      ).representation.Equiv
    ((normalizedInductionFunctor D U).obj
      (twistObject χ z₁ (SmoothRep.pullback r.literalLeviHomeomorph A))).representation :=
  (r.normalizedInductionEquivDynamic _).trans
    (normalizedInductionEquivOfEquiv D U (r.twistInducingEquivDynamic m A z))

private theorem isNormalizerRegular_pullback_sameSubgroup_iff
    {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    {M M' : Subgroup H} (e : M = M') (B : SmoothRep.{0, u, uV} ℂ M') :
    IsNormalizerRegular (SmoothRep.pullback (subgroupCongrContinuous e) B) ↔
      IsNormalizerRegular B := by
  subst M'
  exact ⟨isNormalizerRegular_of_iso (pullbackSubgroupCongrReflIso B),
    isNormalizerRegular_of_iso (pullbackSubgroupCongrReflIso B).symm⟩

/-- Normalizer regularity of an inducing twist is the same in its literal
and dynamic presentations. -/
theorem CocharacterPresentation.isNormalizerRegular_twistDynamic_iff :
    IsNormalizerRegular (twistObject χ z₁ (SmoothRep.pullback r.literalLeviHomeomorph A)) ↔
      IsNormalizerRegular (A.twist (z₀).val.toMonoidHom
        (unramifiedCharacter_isOpen_ker m.normCharacters z₀)) := by
  let e : DynamicOppositeStandardIntertwining.levi χ = levi p :=
    congrArg SubgroupFunctor.rationalPointSubgroup r.levi_eq
  have he : r.literalLeviHomeomorph = subgroupCongrContinuous e :=
    ContinuousMulEquiv.ext fun _ => Subtype.ext rfl
  let E := SmoothRep.mkIso (r.twistInducingEquivDynamic m A z)
  have h := isNormalizerRegular_pullback_sameSubgroup_iff e
    (A.twist (z₀).val.toMonoidHom (unramifiedCharacter_isOpen_ker m.normCharacters z₀))
  rw [← he] at h
  exact ⟨fun hreg => h.mp (isNormalizerRegular_of_iso E.symm hreg),
    fun hreg => isNormalizerRegular_of_iso E (h.mpr hreg)⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylComparison

open DynamicOppositeStandardIntertwining
open WeylOrbits

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}
  {p : SemistandardSpectralIndex i} (m : LeviModel p)
  (χ ξ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
  (hχ : Dynamic.centralizer χ = p.levi) (hξ : Dynamic.centralizer ξ = p.levi)


set_option maxHeartbeats 2600000 in
/-- Changing the representing centralizer keeps the same character on the
literal semistandard Levi. -/
theorem dynamicCharacterEquiv_changeAnchor
    (z : unitaryUnramifiedCharacters (normCharacters χ)) :
    dynamicCharacterEquiv ξ hξ m (rationalUnitaryCharacterIso (parameterChangeIso χ ξ (hξ.trans hχ.symm)) z) =
      dynamicCharacterEquiv χ hχ m z := by
  apply Subtype.ext
  apply ContinuousMonoidHom.ext
  intro x
  rw [dynamicCharacterEquiv_apply, dynamicCharacterEquiv_apply]
  let xξ := dynamicLeviPullback ξ hξ x
  let xχ := dynamicLeviPullback χ hχ x
  let y := (parameterHomeomorph ξ).symm xξ
  have hr : rationalPoints.map (parameterChangeIso χ ξ (hξ.trans hχ.symm)).hom (rationalPoints.map (parameterChangeIso χ ξ (hξ.trans hχ.symm)).inv y) = y := by
    change (y ≫ (parameterChangeIso χ ξ (hξ.trans hχ.symm)).inv.hom.hom) ≫ (parameterChangeIso χ ξ (hξ.trans hχ.symm)).hom.hom.hom = y
    rw [Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id, Grp.id_hom_hom, Category.comp_id]
  have hleft := parameterHomeomorph_parameterChangeIso χ ξ (hξ.trans hχ.symm)
    (rationalPoints.map (parameterChangeIso χ ξ (hξ.trans hχ.symm)).inv y)
  rw [hr, ContinuousMulEquiv.apply_symm_apply] at hleft
  have hx : (parameterHomeomorph χ) (rationalPoints.map (parameterChangeIso χ ξ (hξ.trans hχ.symm)).inv y) = xχ := by
    apply (leviChange χ ξ (hξ.trans hχ.symm)).injective
    rw [← hleft]
    apply Subtype.ext
    simp [xξ, xχ, dynamicLeviPullback, conjugationEquiv_apply]
  have hpt : rationalPoints.map (parameterChangeIso χ ξ (hξ.trans hχ.symm)).inv y = (parameterHomeomorph χ).symm xχ :=
    ((parameterHomeomorph χ).symm_apply_apply _).symm.trans
      (congrArg (parameterHomeomorph χ).symm hx)
  change z.val (rationalPoints.map (parameterChangeIso χ ξ (hξ.trans hχ.symm)).inv y) = z.val ((parameterHomeomorph χ).symm xχ)
  exact congrArg z.val hpt

section WeylBranch

variable {q : SemistandardSpectralIndex i} {hG : IsConnectedReductive G}
  (r : CocharacterPresentation hG p) (rq : CocharacterPresentation hG q)
  (m' : LeviModel q) (hP : torusCentralizer i ≤ p.levi)
  (K : OpenSubgroup (rationalPoints G)) (n : CompactLift (p := p) (q := q) hP K)

set_option hygiene false in
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
set_option hygiene false in
local notation "χg" => (r.hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "hχg" => conjugateAnchor_eq hP K n r.hom r.levi_eq
set_option hygiene false in
local notation "hc" => rq.levi_eq.trans (hχg).symm

set_option maxHeartbeats 2600000 in
/-- The two dynamic transports of the source parameter give the restriction
of its literal Weyl conjugate at the target cocharacter. -/
theorem characterRestrict_conjugateChange
    (z : unitaryUnramifiedCharacters m.normCharacters) :
    rationalUnitaryCharacterIso (parameterChangeIso χg rq.hom hc)
        (rationalUnitaryCharacterIso (parameterConjugationIso r.hom g)
          (SourceDensity.characterRestrict m r z)) =
      SourceDensity.characterRestrict m' rq (conjugateCharacterEquiv hP K n m m' z) := by
  let eT := dynamicCharacterEquiv rq.hom rq.levi_eq m'
  apply eT.injective
  change dynamicCharacterEquiv rq.hom rq.levi_eq m'
    (rationalUnitaryCharacterIso (parameterChangeIso χg rq.hom hc)
      (ActualConjugateLeviV3.unitaryConjugateParameter r.hom g
        (SourceDensity.characterRestrict m r z))) = _
  rw [dynamicCharacterEquiv_changeAnchor m' χg rq.hom hχg rq.levi_eq,
    dynamicCharacterEquiv_conjugate r.hom r.levi_eq m m' hP K n,
    r.characterRestrict_eq_dynamicCharacterEquiv_symm m,
    rq.characterRestrict_eq_dynamicCharacterEquiv_symm m',
    ContinuousMulEquiv.apply_symm_apply, ContinuousMulEquiv.apply_symm_apply]

set_option maxHeartbeats 2400000 in
/-- The inducing representation obtained by compact Weyl conjugation and
change of dynamic anchor is the literal Weyl conjugate read on the target
dynamic Levi. -/
def dynamicConjugateInducingEquiv (A : SmoothRep.{0, u, uV} ℂ (levi p)) :
    (SmoothRep.pullback rq.literalLeviHomeomorph
      (SmoothRep.pullback (leviPullback hP K n) A)).representation.Equiv
    (changeRepresentation χg rq.hom hc
      (conjugateRepresentation r.hom g (SmoothRep.pullback r.literalLeviHomeomorph A))
      ).representation :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ A) fun x => by
    change A.representation (leviPullback hP K n (rq.literalLeviHomeomorph x)) =
      A.representation (r.literalLeviHomeomorph
        ((leviConjugation r.hom g).symm ((leviChange χg rq.hom hc).symm x)))
    congr 1

end WeylBranch

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylComparison

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylComparison
open ActualConjugateLeviCoherence (LeviNormalization)

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalInducedT2 rationalInducedNonarchimedean
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p : SemistandardSpectralIndex i} (r : CocharacterPresentation hG p)

/-- The dynamic inducing object used by the Weyl section charts is the
pullback by the literal Levi point identification. -/
def dynamicInducingPullbackEquiv (A : SmoothRep.{0, u, uV} ℂ (levi p)) :
    (dynamicInducing r A).representation.Equiv
      (SmoothRep.pullback r.literalLeviHomeomorph A).representation :=
  (pullbackDynamicInducingEquiv r A).symm

variable (m : LeviModel p) {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (a : T.toGrp ⟶ m.scheme) (ha : IsSplitComponent a) [(m.splitCenter a).Normal]
  [MeasurableSpace (levi p ⧸ m.splitCenter a)] [BorelSpace (levi p ⧸ m.splitCenter a)]
  (quotientHaar : Measure (levi p ⧸ m.splitCenter a)) [quotientHaar.IsHaarMeasure]
  (A : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (hsq : IsSquareIntegrableModCentralSubgroup (m.splitCenter a)
    (m.splitCenter_le_center a ha) A.obj.representation quotientHaar)

/-- Use the split-central quotient Haar normalization of a literal inducing
object in its dynamic Weyl-section chart. -/
def dynamicInducingLeviNormalization :
    LeviNormalization r.hom (dynamicInducing r A.obj) := by
  let L := r.leviNormalization m a ha quotientHaar A hsq
  let E := dynamicInducingPullbackEquiv r A.obj
  exact normalizationAt L (dynamicInducing r A.obj)
    (isSquareIntegrableModCentralSubgroup_of_equiv L.center L.central E.symm
      L.quotientMeasure L.squareIntegrable)
    ((isIrreducible_iff_of_equiv E).mpr L.irreducible)

/-- The literal quotient measure is recovered at exactly its original
scale. -/
theorem dynamicInducingLeviNormalization_matches :
    let L := dynamicInducingLeviNormalization r m a ha quotientHaar A hsq
    ∃ hZ : L.center.map r.literalLeviHomeomorph.toMonoidHom = m.splitCenter a,
      L.quotientMeasure.map
        (quotientContinuousMulEquiv r.literalLeviHomeomorph (m.splitCenter a) L.center hZ) = quotientHaar :=
  r.leviNormalization_matches m a ha quotientHaar A hsq

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
