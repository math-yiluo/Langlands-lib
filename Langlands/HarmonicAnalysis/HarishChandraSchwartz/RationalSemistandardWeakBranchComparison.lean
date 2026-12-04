import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactSectionCoefficient
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDynamicInductionEquiv
import Langlands.Representation.Plancherel.DynamicDenseRegularUnitaryTwists

/-! # The dynamic normalized induction of a literal section parameter -/

noncomputable section

set_option maxRecDepth 4096
set_option quotPrecheck false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections

open WeylComparison (dynamicInducing)
open ActualCommonLeviV3 (unitaryParameter IsActualSplitCenter)
open ActualCommonLeviTensor (twistObject)
open ActualConjugateLeviCoherence (LeviNormalization)
open DynamicOppositeStandardIntertwining (normCharacters leviNormCharacters parameterTransport)
open DynamicRegularUnitaryInduction

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
  {p : SemistandardSpectralIndex i} (m : LeviModel p) (r : CocharacterPresentation hG p)

/-- The parameter used by the fixed compact chart, written on the literal
unitary character group. -/
def chartUnitaryParameter (z : unitaryUnramifiedCharacters m.normCharacters) :
    unitaryUnramifiedCharacters (normCharacters r.hom) :=
  1 * dynamicParameter m r (m.unitaryCoordinates z)

omit [LocallyOfFiniteType G.X.hom] in
/-- The chart parameter is the character restriction of the literal twist. -/
theorem chartUnitaryParameter_eq_characterRestrict
    (z : unitaryUnramifiedCharacters m.normCharacters) :
    chartUnitaryParameter m r z = SourceDensity.characterRestrict m r z := by
  simp only [chartUnitaryParameter, one_mul, dynamicParameter]
  exact congrArg _ (m.unitaryCoordinates.symm_apply_apply z)

/-- Restriction to the presenting centralizer is an equivalence of the
unitary parameter groups. -/
def chartUnitaryParameterEquiv : unitaryUnramifiedCharacters m.normCharacters ≃ₜ*
    unitaryUnramifiedCharacters (normCharacters r.hom) :=
  (WeylComparison.dynamicCharacterEquiv r.hom r.levi_eq m).symm

theorem chartUnitaryParameterEquiv_apply (z : unitaryUnramifiedCharacters m.normCharacters) :
    chartUnitaryParameterEquiv m r z = chartUnitaryParameter m r z := by
  rw [chartUnitaryParameter_eq_characterRestrict]
  exact (r.characterRestrict_eq_dynamicCharacterEquiv_symm m z).symm

variable (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))

set_option hygiene false in
local notation "χ" => r.hom
set_option hygiene false in
local notation "A" => dynamicInducing r π.obj
set_option hygiene false in
local notation "Xd" z:max => unitaryParameter χ (chartUnitaryParameter m r z)
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative m.normCharacters π
  m.unitaryCoordinates.toMulEquiv (m.unitaryCoordinates z)
set_option hygiene false in
local notation "I" => normalizedInductionFunctor (DynamicOppositeStandardIntertwining.decomposition χ)
  (DynamicOppositeStandardIntertwining.radical_isClosed χ)

/-- The actual twisted inducing object of a literal section is the twist
used by its dynamic compact chart. -/
def chartTwistEquiv (z : unitaryUnramifiedCharacters m.normCharacters) :
    (SmoothRep.pullback r.literalLeviHomeomorph (Az z).val.obj).representation.Equiv
      (twistObject χ (Xd z) A).representation := by
  let B := dynamicInducing r (Az z).val.obj
  let E : B.representation.Equiv (twistObject χ (unitaryParameter χ 1) B).representation :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ B) fun x => by
      apply LinearMap.ext
      intro v
      change B.representation x v = (twistObject χ (unitaryParameter χ 1) B).representation x v
      rw [show (twistObject χ (unitaryParameter χ 1) B).representation x v =
        ((parameterTransport χ (unitaryParameter χ 1)).val x : ℂ) • B.representation x v by rfl]
      rw [parameterTransport_one_apply r, Units.val_one, one_smul]
  exact (dynamicInducingPullbackEquiv r (Az z).val.obj).symm.trans
    (E.trans (sourceTwistEquiv m π r (m.unitaryCoordinates z) 1))

/-- The literal and dynamic normalized inductions of the section parameter
are intertwined over the original ambient group. -/
def normalizedInductionChartEquiv (z : unitaryUnramifiedCharacters m.normCharacters) :
    ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
      (Az z).val.obj).representation.Equiv
    ((I).obj (twistObject χ (Xd z) A)).representation :=
  (r.normalizedInductionEquivDynamic (Az z).val.obj).trans
    (normalizedInductionEquivOfEquiv (DynamicOppositeStandardIntertwining.decomposition χ)
      (DynamicOppositeStandardIntertwining.radical_isClosed χ) (chartTwistEquiv m r π z))

set_option maxHeartbeats 4400000 in
/-- A common dense open locus for the literal normalizer condition and the
irreducibility of its corresponding dynamic induction. -/
theorem exists_denseOpen_chartInduction (L : LeviNormalization χ A) :
    ∃ U : Set (unitaryUnramifiedCharacters m.normCharacters), IsOpen U ∧ Dense U ∧
      ∀ z ∈ U, IsNormalizerRegular (Az z).val.obj ∧
        ((I).obj (twistObject χ (Xd z) A)).IsIrreducible := by
  let : IsSimpleModule (MonoidAlgebra ℂ (DynamicOppositeStandardIntertwining.levi χ))
      (A).representation.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule (A).representation).mp L.irreducible
  have : Nontrivial A :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ (DynamicOppositeStandardIntertwining.levi χ))
      (A).representation.asModule
  obtain ⟨O, hOo, hOd, hO⟩ := exists_denseOpenRegularUnitaryInductions_dynamic χ hG A
    L.center L.central L.quotientMeasure L.splitCenter L.irreducible L.squareIntegrable χ rfl
  let e := chartUnitaryParameterEquiv m r
  refine ⟨e ⁻¹' O, hOo.preimage e.continuous, e.toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr hOd, ?_⟩
  intro z hz
  change e z ∈ O at hz
  rw [chartUnitaryParameterEquiv_apply] at hz
  obtain ⟨hr, hi⟩ := hO _ hz
  refine ⟨?_, hi⟩
  let E := (chartTwistEquiv m r π z).symm.trans (r.twistInducingEquivDynamic m π.obj
    (m.unitaryCoordinates.symm (m.unitaryCoordinates z)))
  apply (r.isNormalizerRegular_twistDynamic_iff m π.obj
    (m.unitaryCoordinates.symm (m.unitaryCoordinates z))).mp
  exact isNormalizerRegular_of_iso (SmoothRep.mkIso E) hr

section WeylBranch

open WeylOrbits ActualConjugateLeviCoherence

variable {q : SemistandardSpectralIndex i} (m' : LeviModel q)
  (rq : CocharacterPresentation hG q) (d : CompactData p)
  (hP : torusCentralizer i ≤ p.levi) (n : CompactLift (p := p) (q := q) hP d.compact)

set_option hygiene false in
local notation "θ" => conjugateCharacterEquiv hP d.compact n m m'
set_option hygiene false in
local notation "Π" => conjugateBase hP d.compact n π
set_option hygiene false in
local notation "I₀" => normalizedInductionFunctor (decomposition p) (isClosed_radical p)
set_option hygiene false in
local notation "I₁" => normalizedInductionFunctor (decomposition q) (isClosed_radical q)
set_option hygiene false in
local notation "I'" => normalizedInductionFunctor
  (DynamicOppositeStandardIntertwining.decomposition rq.hom)
  (DynamicOppositeStandardIntertwining.radical_isClosed rq.hom)
set_option hygiene false in
local notation "B" z:max => twistObject rq.hom (unitaryParameter rq.hom
  (chartUnitaryParameter m' rq ((θ) z))) (dynamicInducing rq (Π).obj)

set_option hygiene false in
local notation "Aconj" z:max => (conjugateRepresentative hP d.compact n m m' π (Az z)).val.obj

/-- In the target chart, the twisted inducing object is the pullback of
the transported source representative. -/
def chartTwistEquiv_conjugate (z : unitaryUnramifiedCharacters m.normCharacters) :
    (SmoothRep.pullback rq.literalLeviHomeomorph (Aconj z)).representation.Equiv
      (B z).representation := by
  let e := conjugateUnitaryCoordinates m m' hP d.compact n
  let w := m.unitaryCoordinates z
  let w' := m'.unitaryCoordinates ((θ) z)
  have hw : e w = w' := by
    change m'.unitaryCoordinates ((θ) (m.unitaryCoordinates.symm (m.unitaryCoordinates z))) = _
    rw [ContinuousMulEquiv.symm_apply_apply]
  have C : (Aconj z).representation.Equiv
      (unitaryOrbitParameterRepresentative m'.normCharacters (Π)
        m'.unitaryCoordinates.toMulEquiv w').val.obj.representation := by
    have hc := conjugateParameterInducingEquiv m m' hP d.compact n π w'
    have he : e.symm w' = w := by rw [← hw, e.symm_apply_apply]
    rwa [he] at hc
  let eC := SmoothRep.equivOfIso
    ((SmoothRep.pullbackFunctor rq.literalLeviHomeomorph).mapIso (SmoothRep.mkIso C))
  exact eC.trans (chartTwistEquiv m' rq Π ((θ) z))

variable (d' : CompactData q) (hK : d'.compact = d.compact) (L : LeviNormalization χ A)
  (T : ComparisonFamily m d hP n π) (hT : IsActualFamily m d d' hP n π r rq hK L T)

include hK L T hT in
set_option maxHeartbeats 4400000 in
/-- At an irreducible point the realizing Weyl comparison determines an
ambient equivalence into the dynamic normalized induction of the branch. -/
theorem nonempty_equiv_normalizedInduction_chart_conjugate
    (z : unitaryUnramifiedCharacters m.normCharacters)
    (hSrc : ((I).obj (twistObject χ (Xd z) A)).IsIrreducible)
    (hTarget : ((I').obj (B z)).IsIrreducible) :
    Nonempty (((I₀).obj (Az z).val.obj).representation.Equiv ((I').obj (B z)).representation) := by
  let eI := (rq.normalizedInductionEquivDynamic (Aconj z)).trans (normalizedInductionEquivOfEquiv
    (DynamicOppositeStandardIntertwining.decomposition rq.hom)
    (DynamicOppositeStandardIntertwining.radical_isClosed rq.hom)
    (chartTwistEquiv_conjugate m π m' rq d hP n z))
  have h₀ : ((I₀).obj (Az z).val.obj).IsIrreducible :=
    (isIrreducible_iff_of_equiv (normalizedInductionChartEquiv m r π z)).mpr hSrc
  have h₁ : ((I₁).obj (Aconj z)).IsIrreducible :=
    (isIrreducible_iff_of_equiv eI).mpr hTarget
  obtain ⟨E⟩ := nonempty_equiv_normalizedInduction_of_actualFamily m d r π L m' d' rq
    hP n hK T hT (Az z) h₀ h₁
  exact ⟨E.trans eI⟩

end WeylBranch

end Langlands.HarishChandraSchwartz.RationalSemistandard.WeylSections
