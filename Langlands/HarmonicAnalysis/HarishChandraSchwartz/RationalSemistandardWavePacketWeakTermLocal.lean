import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakChartDensity
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakTermChart
import Langlands.Representation.Plancherel.RationalUnramifiedTensorContinuity
import Langlands.Representation.Plancherel.RationalUnitaryPoleShift
import Langlands.Representation.Plancherel.ActualConjugateLeviParameterTransport
import Langlands.Representation.Plancherel.RationalUnitaryRegularConull
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPoleChart

/-! # The local cleared form of the regularized Weyl coefficient -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition
open DynamicOppositeStandardIntertwining (normCharacters)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open ActualCommonLeviTensor (twistObject dualTwistEquiv)
open UnramifiedOperatorFamily
open RationalPlancherelDensity

open private oppositeIndex oppositeParabolic oppositeLift comparedOppositeValue
  regularizedWeakIntertwiningFiber modulusParameter
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

open private pairFullDomain_continuation
  from Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof

attribute [local instance]
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningIsTopologicalGroup
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningT2Space2
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningLocallyCompactSpace
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningNonarchimedeanGroup
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  DynamicOppositeCanonicalScalar.centralizerFiniteType

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
  {hG : IsConnectedReductive G}
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  {a : ∀ p, (T p).toGrp ⟶ (chosenLeviModel p).scheme} {ha : ∀ p, IsSplitComponent (a p)}
  [∀ p, ((chosenLeviModel p).splitCenter (a p)).Normal]
  [∀ p, MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (hi : IsMaximalSplitTorus i)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "Kd" => (d t.1).compact
set_option hygiene false in
local notation "hKd" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hP Kd n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "BgOf" A:max =>
  conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r (A).val.obj)
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
set_option hygiene false in
local notation "hδ" => squaredModulus_of_centralSplitTorusCharacter χg i
  (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq
  (r').cocharacter (P').centralizer_eq centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "hδ'" => squaredModulus_of_centralSplitTorusCharacter χg i
  (r').cocharacter (P').centralizer_eq (C.presentation (oppositeIndex r')).cocharacter
  (Pbar).centralizer_eq centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "Domain" => pairFullDomainRegion χg Kd hKd
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
set_option hygiene false in
local notation "ReverseDomain" => pairFullDomainRegion χg Kd hKd
  (P').cocharacter (P').centralizer_eq (Pbar).cocharacter
set_option hygiene false in
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG Kd hKd
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
set_option hygiene false in
local notation "ReverseOperator" => DynamicCommonLeviCompact.compactFamily χg hG Kd hKd
  (P').cocharacter (P').centralizer_eq (P').iwasawa
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa hδ'
set_option hygiene false in
local notation "Lg" => DynamicOppositeStandardIntertwining.parameterScheme χg
set_option hygiene false in
local notation "hpg" => DynamicOppositeCanonicalScalar.parameterProjection_continuous χg
set_option hygiene false in
local notation "hLg" =>
  DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive χg hG
set_option hygiene false in
local notation "BarPicture" A:max => CompactInductionPicture
  (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd (BgOf A).contragredient
set_option hygiene false in
local notation "Ug" => unitaryUnramifiedCharacters (normCharacters χg)

variable (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

set_option hygiene false in
local notation "model" => chosenLeviModel t.1
set_option hygiene false in
local notation "eT" => (model).unitaryCoordinates.toMulEquiv
set_option hygiene false in
local notation "twistAt" x:max => discreteSeriesOrbitMap ((model).splitCenter (a t.1))
  ((model).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) (model).normCharacters
  (discreteSeriesClass ((model).splitCenter (a t.1))
    ((model).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) (base a ha mu t)
    (orbitRepresentative_isSquareIntegrable (model) (a t.1) (ha t.1) (mu t.1) t.2)) x
set_option hygiene false in
local notation "Ψ" => (characterRestrictEquiv (model) r).trans (unitaryConjugateEquiv (r).hom g)
set_option hygiene false in
local notation "A₀" => baseRepresentative (model) (base a ha mu t)

set_option hygiene false in
local notation "TargetPicture" A:max => CompactInductionPicture
  (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd (BgOf A).contragredient
set_option hygiene false in
local notation "BarPictureB" A:max => CompactInductionPicture
  (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq) Kd (BgOf A)
set_option hygiene false in
local notation "TargetPictureB" A:max => CompactInductionPicture
  (commonDecomposition χg (P').cocharacter (P').centralizer_eq) Kd (BgOf A)
set_option hygiene false in
local notation "Rg" => unramifiedRegularFunctions (normCharacters χg)
set_option hygiene false in
local notation "Xg" => unramifiedCharacters (normCharacters χg)

set_option hygiene false in
local notation "χ" => (r).hom
set_option hygiene false in
local notation "π" => base a ha mu t
set_option hygiene false in
local notation "qbar" => oppositeIndex (C.presentation q)
set_option hygiene false in
local notation "nbar" => oppositeLift C n
set_option hygiene false in
local notation "rbar" => C.presentation qbar
set_option hygiene false in
local notation "gb" => (compactPoint hP Kd nbar : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χgb" => (χ ≫ (G.innerIso gb).hom)
set_option hygiene false in
local notation "zgb" => unitaryConjugateParameter χ gb
set_option hygiene false in
local notation "pUgb" => ActualCommonLeviV3.unitaryParameter χgb
set_option hygiene false in
local notation "DynGb" A:max => conjugateRepresentation χ gb (WeylComparison.dynamicInducing r (A).val.obj)
set_option hygiene false in
local notation "TwGb" A:max z:max => ActualCommonLeviTensor.twistObject χgb (pUgb z) (DynGb A)
set_option hygiene false in
local notation "Az" z:max => unitaryOrbitParameterRepresentative (chosenLeviModel t.1).normCharacters π
  (chosenLeviModel t.1).unitaryCoordinates.toMulEquiv z
set_option hygiene false in
local notation "zsb" z:max =>
  (conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar) hP Kd nbar).symm z
set_option hygiene false in
local notation "Tbar" => C.fiberComparison t qbar nbar

set_option hygiene false in
local notation "P₁b" => WeylComparison.targetParabolic r rbar (d t.1) (d qbar) hP nbar
  (C.sameCompact t.1 qbar)

set_option hygiene false in
local notation "A₀b" => conjugateRepresentation χ gb
  (WeylComparison.dynamicInducing r (baseRepresentative (chosenLeviModel t.1) π).val.obj)
set_option hygiene false in
local notation "P'c" => (@ActualCommonLeviCoherence.ParabolicPresentation.cocharacter _ _ _ _ _ χgb Kd P')
set_option hygiene false in
local notation "P'z" => (@ActualCommonLeviCoherence.ParabolicPresentation.centralizer_eq _ _ _ _ _ χgb Kd P')
set_option hygiene false in
local notation "P'i" => (@ActualCommonLeviCoherence.ParabolicPresentation.iwasawa _ _ _ _ _ χgb Kd P')
set_option hygiene false in
local notation "hδb" => DynamicCommonLeviComposition.squaredModulus_of_centralSplitTorusCharacter χgb i
  (rbar).cocharacter (P₁b).centralizer_eq (r').cocharacter (P').centralizer_eq
  centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "zεb" ε:max => pUgb (zgb 1) * modulusParameter χgb (rbar).hom (P₁b).centralizer_eq hG ε
set_option hygiene false in
local notation "mχb" m:max => (⟨(m).val, by
  exact (show (m).val ∈ DynamicOppositeStandardIntertwining.levi χg by
    change (m).val ∈ (Dynamic.centralizer χg).rationalPointSubgroup
    rw [← ((r').levi_eq.symm.trans (P').centralizer_eq)]
    exact (m).property)⟩ : DynamicOppositeStandardIntertwining.levi χgb)
set_option hygiene false in
local notation "Xb" => unramifiedCharacters
  (DynamicOppositeStandardIntertwining.normCharacters χgb)
set_option hygiene false in
local notation "Rb" => unramifiedRegularFunctions
  (DynamicOppositeStandardIntertwining.normCharacters χgb)
set_option hygiene false in
local notation "Ωb" A:max => DynamicCommonLeviComposition.pairFullDomainRegion χgb Kd hKd (P₁b).cocharacter
  (P₁b).centralizer_eq P'c A
set_option hygiene false in
local notation "Jb" A:max => DynamicCommonLeviCompact.compactFamily χgb hG Kd hKd (P₁b).cocharacter
  (P₁b).centralizer_eq (P₁b).iwasawa P'c P'z P'i hδb A
set_option hygiene false in
local notation "V₀b" A:max => CompactInductionPicture
  (DynamicCommonLeviComposition.commonDecomposition χgb (P₁b).cocharacter (P₁b).centralizer_eq) Kd A
set_option hygiene false in
local notation "V₁b" A:max => CompactInductionPicture
  (DynamicCommonLeviComposition.commonDecomposition χgb P'c P'z) Kd A


set_option hygiene false in
local notation "τb" z:max => pUgb (zgb (1 * dynamicParameter (chosenLeviModel t.1) r (zsb z)))
set_option hygiene false in
local notation "Wvec" z:max => (targetChartEquivAt (chosenLeviModel t.1) (chosenLeviModel qbar)
    (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) 1).symm
  ((parameterFiberCompactEquiv (chosenLeviModel qbar) (d qbar) (conjugateBase hP Kd nbar π) z)
    ((productInducedCoefficientTransport (decomposition qbar) (isClosed_radical qbar)
        (conjugateParameterInducingEquiv (chosenLeviModel t.1) (chosenLeviModel qbar) hP Kd nbar π z))
      (Tbar (Az (zsb z)) (v.val (Az (zsb z))))))
set_option hygiene false in
local notation "zc" x:max => conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar)
  hP Kd nbar ((model).unitaryCoordinates.toMulEquiv x)

set_option hygiene false in
local notation "zεn" ε:max => unitaryParameter χg (unitaryConjugateParameter (r).hom g 1) *
  modulusParameter χg (C.presentation (oppositeIndex r')).hom (Pbar).centralizer_eq hG ε

set_option backward.isDefEq.respectTransparency.types false in
/-- `conjugateDynamicEquiv` for the opposite compact lift, between orbit representatives. -/
def conjugateDynamicEquivU {A B : UnitaryOrbitRepresentative (model).normCharacters π}
    (e : A.val.obj.representation.Equiv B.val.obj.representation) :
    (DynGb A).representation.Equiv (DynGb B).representation :=
  conjugateDynamicEquiv C nbar e

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
set_option linter.unusedVariables false in
set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- The local cleared form from clearing presentations of the two forward integrals on the
conjugated base object, written for the compact lift of the opposite comparison. -/
theorem exists_localClearedForm_of_clearing
    (Qr rem₁ rem₂ : Rg) (hrem₁ : ∀ u, rem₁.val (unitaryToUnramified Lg u) ≠ 0)
    (hrem₂ : ∀ u, rem₂.val (unitaryToUnramified Lg u) ≠ 0)
    (v : Sections t) (m : levi q) (x₀ : unitaryUnramifiedCharacters (model).normCharacters)
    (p₀b : RationalOperatorContinuationData (Ωb A₀b) (Jb A₀b)) (D₀b : Set Xb)
    (hD₀b : IsOpen D₀b) (hne₀b : D₀b.Nonempty) (hD₀Ωb : D₀b ⊆ Ωb A₀b) (c₀b : Rb) (hc₀b : c₀b ≠ 0)
    (N₀b : Xb → V₀b A₀b →ₗ[ℂ] V₁b A₀b)
    (hN₀b : IsPolynomialOperatorOn Set.univ (fun z => N₀b z.val)) (hcl₀b : IsClearing p₀b c₀b N₀b)
    (hc₀v : ∀ y : Xb, c₀b.val y = rem₂.val y⁻¹ * Qr.val y⁻¹)
    (p₁b : RationalOperatorContinuationData (Ωb (A₀b).contragredient) (Jb (A₀b).contragredient))
    (D₁b : Set Xb) (hD₁b : IsOpen D₁b) (hne₁b : D₁b.Nonempty)
    (hD₁Ωb : D₁b ⊆ Ωb (A₀b).contragredient) (c₁b : Rb) (hc₁b : c₁b ≠ 0)
    (N₁b : Xb → V₀b (A₀b).contragredient →ₗ[ℂ] V₁b (A₀b).contragredient)
    (hN₁b : IsPolynomialOperatorOn Set.univ (fun z => N₁b z.val)) (hcl₁b : IsClearing p₁b c₁b N₁b)
    (hc₁v : ∀ y : Xb, c₁b.val y = rem₁.val y * Qr.val y) :
    ∃ (U : Set (unitaryUnramifiedCharacters (model).normCharacters)) (ε₁ : ℝ)
      (Gf : unitaryUnramifiedCharacters (model).normCharacters × ℝ → ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₁ ∧ ContinuousOn Gf (U ×ˢ Set.Ico 0 ε₁) ∧
      ∀ x ∈ U, ∀ ε ∈ Set.Ioo 0 ε₁,
        Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) ≠ 0 →
        Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) ≠ 0 →
        ∀ A : Representatives a ha mu t,
          GlobalSynthesis.componentOrbitPoint a ha mu t A = twistAt x →
          Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) *
            Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) *
            regularizedWeakIntertwiningFiber C n A hi v m ε = Gf (x, ε) := by
  -- the finite smooth expansion of the target compact pictures of the opposite comparison
  obtain ⟨Uact⟩ := WeylSections.nonempty_baseActualComparison (d t.1) (d qbar) hP nbar π r rbar
    (C.sameCompact t.1 qbar) (C.normalization t) (C.sourceNormalization t)
  have hsm := WeylSections.finiteSmooth_targetCompact (chosenLeviModel t.1) (chosenLeviModel qbar)
    (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) (C.normalization t) Uact Tbar
    (C.fiberComparison_isActual t qbar nbar) v
  obtain ⟨nf, ff, ww, hfw⟩ := (mem_finiteSmoothFamilies_iff _ _ _).mp hsm
  -- the parameter paths
  have hτc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters =>
      unitaryToUnramified Lg (Ψ x)⁻¹) :=
    (continuous_subtype_val.subtype_mk _).comp ((Ψ).continuous.inv)
  have hzc : Continuous (fun ε : ℝ => zεn ε) :=
    continuous_const.mul (continuous_modulusParameter χg (C.presentation (oppositeIndex r')).hom
      (Pbar).centralizer_eq hG)
  have hz0 : zεn 0 = 1 := by
    rw [modulusParameter_zero, mul_one, map_one, map_one]
  -- the open set where both remainders are nonzero
  let O : Set (unitaryUnramifiedCharacters (model).normCharacters × ℝ) :=
    {p | rem₂.val (unitaryToUnramified Lg (Ψ p.1)⁻¹ * (zεn p.2)⁻¹) ≠ 0 ∧
      rem₁.val (unitaryToUnramified Lg (Ψ p.1)⁻¹) ≠ 0}
  have hO : IsOpen O := by
    refine IsOpen.inter (isOpen_ne_fun ?_ continuous_const) (isOpen_ne_fun ?_ continuous_const)
    · exact (continuous_unramifiedRegularFunction _ _).comp
        ((hτc.comp continuous_fst).mul (hzc.comp continuous_snd).inv)
    · exact (continuous_unramifiedRegularFunction _ _).comp (hτc.comp continuous_fst)
  have hshift0 : ∀ x : unitaryUnramifiedCharacters (model).normCharacters,
      unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn 0)⁻¹ = unitaryToUnramified Lg (Ψ x)⁻¹ := fun x =>
    (congrArg (fun y => unitaryToUnramified Lg (Ψ x)⁻¹ * y⁻¹) hz0).trans (by simp)
  have hx₀O : (x₀, (0 : ℝ)) ∈ O :=
    ⟨(congrArg (fun y => rem₂.val y ≠ 0) (hshift0 x₀)).mpr
      (hrem₂ (Ψ x₀)⁻¹), hrem₁ (Ψ x₀)⁻¹⟩
  obtain ⟨U', hU', V', hV', hUV⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds hx₀O)
  obtain ⟨U, hUU', hUo, hx₀U⟩ := mem_nhds_iff.mp hU'
  obtain ⟨ε₁, hε₁, hball⟩ := Metric.mem_nhds_iff.mp hV'
  have hUO : ∀ x ∈ U, ∀ ε ∈ Set.Ico 0 ε₁, (x, ε) ∈ O := fun x hx ε hε =>
    hUV ⟨hUU' hx, hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
      exact hε.2)⟩
  -- the conjugated chart parameter of the opposite comparison
  have hτx : ∀ x : unitaryUnramifiedCharacters (model).normCharacters,
      τb (zc x) = unitaryToUnramified Lg (Ψ x) := by
    intro x
    have h1 : zsb (zc x) = (model).unitaryCoordinates.toMulEquiv x :=
      (conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar) hP Kd
        nbar).symm_apply_apply _
    rw [h1, one_mul]
    change pUgb (zgb (SourceDensity.characterRestrict (model) r
      ((model).unitaryCoordinates.toMulEquiv.symm ((model).unitaryCoordinates.toMulEquiv x)))) = _
    rw [MulEquiv.symm_apply_apply]
    rfl
  have hone : (DynamicOppositeStandardIntertwining.parameterTransport χgb
      (pUgb (zgb 1))).val.toMonoidHom = 1 := by
    rw [map_one, map_one, map_one]
    rfl
  have hpg1 : pUgb (zgb 1) = 1 := by rw [map_one, map_one]
  have halg : ∀ (g0 tm X0 q1 q2 s1 s2 b0 b1 : ℂ), q1 ≠ 0 → q2 ≠ 0 → b0 = s2 * q2 →
      b1 = s1 * q1 → q1 * q2 * (g0 * (tm * ((b0⁻¹ * b1⁻¹) * X0))) =
        g0 * (tm * ((s2 * s1)⁻¹ * X0)) := by
    intro g0 tm X0 q1 q2 s1 s2 b0 b1 h1 h2 h0 h1'
    subst h0 h1'
    field_simp
  refine ⟨U, ε₁, fun p => (SourceConstants.gammaReal r Kd hKd : ℂ)⁻¹ *
      (((DynamicOppositeStandardIntertwining.parameterTransport χgb (τb (zc p.1))).val (mχb m) : ℂ) *
        ((rem₂.val (unitaryToUnramified Lg (Ψ p.1)⁻¹ * (zεn p.2)⁻¹) *
            rem₁.val (unitaryToUnramified Lg (Ψ p.1)⁻¹))⁻¹ *
          compactOppositeCoefficientAt χgb Kd P' A₀b (mχb m)
            (TensorProduct.map (N₀b (τb (zc p.1) * zεb p.2))
              (N₁b ((τb (zc p.1))⁻¹ * (pUgb (zgb 1))⁻¹)) (Wvec (zc p.1))))),
    hUo, hx₀U, hε₁, ?_, ?_⟩
  · -- continuity of the cleared expression
    have hΨc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters =>
        unitaryToUnramified Lg (Ψ x)) :=
      continuous_subtype_val.subtype_mk _ |>.comp (Ψ).continuous
    have hzcc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters => zc x) :=
      (conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar) hP Kd
        nbar).continuous.comp (model).unitaryCoordinates.continuous
    have hτfun : (fun x : unitaryUnramifiedCharacters (model).normCharacters => τb (zc x)) =
        fun x => unitaryToUnramified Lg (Ψ x) := funext hτx
    have hτbc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters =>
        τb (zc x)) := by
      rw [hτfun]
      exact hΨc
    have hzbc : Continuous (fun ε : ℝ => zεb ε) := hzc
    -- the twisting character at `m`
    have hτm : Continuous (fun p : unitaryUnramifiedCharacters (model).normCharacters × ℝ =>
        ((DynamicOppositeStandardIntertwining.parameterTransport χgb (τb (zc p.1))).val
          (mχb m) : ℂ)) :=
      (Units.continuous_val.comp ((continuous_eval_const _).comp continuous_subtype_val)).comp
        ((DynamicOppositeStandardIntertwining.parameterTransport χgb).continuous.comp
          (hτbc.comp continuous_fst))
    -- the remainders
    have hr : Continuous (fun p : unitaryUnramifiedCharacters (model).normCharacters × ℝ =>
        rem₂.val (unitaryToUnramified Lg (Ψ p.1)⁻¹ * (zεn p.2)⁻¹) *
          rem₁.val (unitaryToUnramified Lg (Ψ p.1)⁻¹)) :=
      ((continuous_unramifiedRegularFunction _ _).comp
        ((hτc.comp continuous_fst).mul (hzc.comp continuous_snd).inv)).mul
      ((continuous_unramifiedRegularFunction _ _).comp (hτc.comp continuous_fst))
    have hrne : ∀ p ∈ U ×ˢ Set.Ico 0 ε₁,
        rem₂.val (unitaryToUnramified Lg (Ψ p.1)⁻¹ * (zεn p.2)⁻¹) *
          rem₁.val (unitaryToUnramified Lg (Ψ p.1)⁻¹) ≠ 0 := fun p hp =>
      mul_ne_zero (hUO p.1 hp.1 p.2 hp.2).1 (hUO p.1 hp.1 p.2 hp.2).2
    -- the cleared coefficient
    have hW : ∀ z, Wvec z = ∑ i, (ff i).val z • (targetChartEquivAt (chosenLeviModel t.1)
        (chosenLeviModel qbar) (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) 1).symm
          (ww i) := by
      intro z
      refine (congrArg (targetChartEquivAt (chosenLeviModel t.1) (chosenLeviModel qbar) (d t.1)
        (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) 1).symm (hfw z)).trans ?_
      exact (_root_.map_sum (targetChartEquivAt (chosenLeviModel t.1) (chosenLeviModel qbar)
        (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) 1).symm.toLinearMap _ _).trans
        (Finset.sum_congr rfl fun i _ => (targetChartEquivAt (chosenLeviModel t.1)
          (chosenLeviModel qbar) (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar)
            1).symm.toLinearMap.map_smul _ _)
    have hX := continuous_tensorMap_polynomial_sum N₀b hN₀b N₁b hN₁b
      (compactOppositeCoefficientAt χgb Kd P' A₀b (mχb m))
      (y := fun p : unitaryUnramifiedCharacters (model).normCharacters × ℝ =>
        τb (zc p.1) * zεb p.2)
      (y' := fun p : unitaryUnramifiedCharacters (model).normCharacters × ℝ =>
        (τb (zc p.1))⁻¹ * (pUgb (zgb 1))⁻¹)
      ((hτbc.comp continuous_fst).mul (hzbc.comp continuous_snd))
      ((hτbc.comp continuous_fst).inv.mul continuous_const)
      (fun i p => (ff i).val (zc p.1))
      (fun i => (IsSmoothFiniteTorusFunction.continuous (ff i).property).comp
        (hzcc.comp continuous_fst))
      (fun i => (targetChartEquivAt (chosenLeviModel t.1) (chosenLeviModel qbar) (d t.1)
        (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) 1).symm (ww i))
    have hXe : (fun p : unitaryUnramifiedCharacters (model).normCharacters × ℝ =>
        compactOppositeCoefficientAt χgb Kd P' A₀b (mχb m)
          (TensorProduct.map (N₀b (τb (zc p.1) * zεb p.2))
            (N₁b ((τb (zc p.1))⁻¹ * (pUgb (zgb 1))⁻¹)) (Wvec (zc p.1)))) =
        fun p => compactOppositeCoefficientAt χgb Kd P' A₀b (mχb m)
          (TensorProduct.map (N₀b (τb (zc p.1) * zεb p.2))
            (N₁b ((τb (zc p.1))⁻¹ * (pUgb (zgb 1))⁻¹))
            (∑ i, (ff i).val (zc p.1) • (targetChartEquivAt (chosenLeviModel t.1)
              (chosenLeviModel qbar) (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar)
                1).symm (ww i))) :=
      funext fun p => congrArg (fun w => compactOppositeCoefficientAt χgb Kd P' A₀b (mχb m)
        (TensorProduct.map (N₀b (τb (zc p.1) * zεb p.2))
          (N₁b ((τb (zc p.1))⁻¹ * (pUgb (zgb 1))⁻¹)) w)) (hW (zc p.1))
    have hXc : Continuous (fun p : unitaryUnramifiedCharacters (model).normCharacters × ℝ =>
        compactOppositeCoefficientAt χgb Kd P' A₀b (mχb m)
          (TensorProduct.map (N₀b (τb (zc p.1) * zεb p.2))
            (N₁b ((τb (zc p.1))⁻¹ * (pUgb (zgb 1))⁻¹)) (Wvec (zc p.1)))) := by
      rw [hXe]
      exact hX
    exact continuousOn_const.mul (hτm.continuousOn.mul
      ((hr.continuousOn.inv₀ hrne).mul hXc.continuousOn))
  · intro x hx ε hε hQ1 hQ2 A hA
    -- an isomorphism of the literal twist with `A`
    have h1 : GlobalSynthesis.componentOrbitPoint a ha mu t (Az (zsb (zc x))) =
        twistAt ((model).unitaryCoordinates.toMulEquiv.symm (zsb (zc x))) :=
      Subtype.ext (Subtype.ext rfl)
    have hzx : (model).unitaryCoordinates.toMulEquiv.symm (zsb (zc x)) = x := by
      rw [(conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar) hP Kd
        nbar).symm_apply_apply, MulEquiv.symm_apply_apply]
    rw [hzx] at h1
    have hclass : (Quotient.mk _ (Az (zsb (zc x))).val :
        SmoothDualClass.{0, u, uV} (k := ℂ) (G := levi t.1)) = Quotient.mk _ A.val :=
      congrArg (fun ω => ω.val.val) (h1.trans hA.symm)
    have eA : (Az (zsb (zc x))).val.obj.representation.Equiv A.val.obj.representation :=
      SmoothRep.equivOfIso ((irreducibleAdmissibleProperty (k := ℂ) (G := levi t.1)).ι.mapIso
        (Classical.choice (Quotient.exact hclass)))
    have Etw : (TwGb (Az (zsb (zc x))) (zgb 1)).representation.Equiv
        (TwGb A (zgb 1)).representation :=
      ((ActualCommonLeviCompactTensor.trivialTwistEquiv χgb (DynGb (Az (zsb (zc x))))
          (pUgb (zgb 1)) hone).trans (conjugateDynamicEquivU C n eA)).trans
        (ActualCommonLeviCompactTensor.trivialTwistEquiv χgb (DynGb A) (pUgb (zgb 1)) hone).symm
    -- the parameters of the two clearing values
    have hp0 : (τb (zc x) * zεb ε)⁻¹ = unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹ := by
      rw [hτx x, mul_inv]
      rfl
    have hp1 : (τb (zc x))⁻¹ * (pUgb (zgb 1))⁻¹ = unitaryToUnramified Lg (Ψ x)⁻¹ := by
      rw [hτx x, hpg1, inv_one, mul_one]
      rfl
    have hc0' : c₀b.val (τb (zc x) * zεb ε) =
        rem₂.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) *
          Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) :=
      (hc₀v _).trans (congrArg₂ (· * ·) (congrArg rem₂.val hp0) (congrArg Qr.val hp0))
    have hc1' : c₁b.val ((τb (zc x))⁻¹ * (pUgb (zgb 1))⁻¹) =
        rem₁.val (unitaryToUnramified Lg (Ψ x)⁻¹) * Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) :=
      (hc₁v _).trans (congrArg₂ (· * ·) (congrArg rem₁.val hp1) (congrArg Qr.val hp1))
    have hOx := hUO x hx ε ⟨hε.1.le, hε.2⟩
    have hy : c₀b.val (τb (zc x) * zεb ε) ≠ 0 := by
      rw [hc0']
      exact mul_ne_zero hOx.1 hQ2
    have hz : c₁b.val ((τb (zc x))⁻¹ * (pUgb (zgb 1))⁻¹) ≠ 0 := by
      rw [hc1']
      exact mul_ne_zero hOx.2 hQ1
    have hf := regularizedWeakIntertwiningFiber_eq_cleared C n hi (A := A) v m ε (zc x) eA Etw hone
      p₀b hD₀b hne₀b hD₀Ωb c₀b hc₀b N₀b hN₀b hcl₀b p₁b hD₁b hne₁b hD₁Ωb c₁b hc₁b N₁b hN₁b hcl₁b
      hy hz
    exact (congrArg (fun F => Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) *
      Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) * F) hf).trans
      (halg _ _ _ _ _ _ _ _ _ hQ1 hQ2 hc0' hc1')


set_option linter.unusedVariables false in
set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The local cleared form of the regularized Weyl coefficient.** Let `Q` be a regular
function on the parameters of the conjugated Levi whose square is bounded by the orbit density
in the twisting chart. Near every chart point `x₀` there are an open neighbourhood `U`, an
`ε₁ > 0` and a function `G`, continuous on `U × [0, ε₁)`, such that at every `x ∈ U` and
`ε ∈ (0, ε₁)` where `Q((Ψ x)⁻¹)` and `Q((Ψ x)⁻¹ zε⁻¹)` are nonzero, and every representative `A`
of the twist of the base point by `x`, the regularized Weyl fiber of `A` multiplied by these two
values of `Q` is `G(x, ε)`. -/
theorem exists_localClearedForm
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (Qr : Rg) (hQr : Qr ≠ 0) (Cr : ℝ) (hCr : 0 ≤ Cr)
    (hbound : ∀ x : unitaryUnramifiedCharacters (model).normCharacters,
      ‖Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ ^ 2 ≤
        Cr * ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x)‖)
    (v : Sections t) (m : levi q) (x₀ : unitaryUnramifiedCharacters (model).normCharacters) :
    ∃ (U : Set (unitaryUnramifiedCharacters (model).normCharacters)) (ε₁ : ℝ)
      (Gf : unitaryUnramifiedCharacters (model).normCharacters × ℝ → ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₁ ∧ ContinuousOn Gf (U ×ˢ Set.Ico 0 ε₁) ∧
      ∀ x ∈ U, ∀ ε ∈ Set.Ioo 0 ε₁,
        Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) ≠ 0 →
        Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) ≠ 0 →
        ∀ A : Representatives a ha mu t,
          GlobalSynthesis.componentOrbitPoint a ha mu t A = twistAt x →
          Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) *
            Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) *
            regularizedWeakIntertwiningFiber C n A hi v m ε = Gf (x, ε) := by
  obtain ⟨p₁, p₂, D₁, D₂, E, hD₁, hne₁, hD₁Ω, hD₂, hne₂, hD₂Ω, hE, hneE, hE₁, hE₂, hscalar⟩ :=
    exists_dualScalarContinuations C n A₀ hi
  have hCr' : 0 ≤ Cr * |plancherelDensityConstant i (r).cocharacter (Q t).compact
      (Q t).isCompact| := mul_nonneg hCr (abs_nonneg _)
  obtain ⟨pres₁, pres₂, N₁, N₂, hN₁, hN₂, hcl₁, hcl₂⟩ := exists_dualPoleData_of_sqBound C n A₀ hi
    Q hν hsrc p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω hE hneE hE₁ hE₂ hscalar Qr _ hCr'
    (fun v ℓ hℓ hreg y => sq_le_unitaryValue_of_density C n hi Q hν hsrc p₁ p₂ hD₁ hne₁ hD₁Ω
      hD₂ hne₂ hD₂Ω hE hneE hE₁ hE₂ hscalar Qr Cr hbound v ℓ hℓ hreg y)
  have hcl₁' := DynamicCommonLeviPairTransposeClearing.clearing_of_polePresentation χg hG
    p₁.denominator p₁.numerator p₁.polynomial pres₁ Qr N₁ hN₁ hcl₁
  have hcl₂' := DynamicCommonLeviPairTransposeClearing.clearing_of_polePresentation χg hG
    p₂.denominator p₂.numerator p₂.polynomial pres₂ Qr N₂ hN₂ hcl₂
  obtain ⟨p₀, D₀, hD₀, hne₀, hD₀Ω, N₀, hN₀, hcl₀⟩ := exists_forwardTransposeClearing C n hi Q hν
    hsrc p₂ (pres₂.factors.remainder * Qr) N₂ hN₂ hcl₂'
  have hc0 : IsClearing p₀ (unramifiedRegularInversion (normCharacters χg)
      (pres₂.factors.remainder * Qr)) N₀ := hcl₀
  have hc1 : IsClearing p₁ (pres₁.factors.remainder * Qr) N₁ := hcl₁'
  have hdom := rationalUnramifiedRegularFunctions_isDomain Lg hpg hLg
  have hrem₁ : pres₁.factors.remainder ≠ 0 := fun h0 =>
    pres₁.factors.remainder_nonzero 1 (by rw [h0]; rfl)
  have hrem₂ : pres₂.factors.remainder ≠ 0 := fun h0 =>
    pres₂.factors.remainder_nonzero 1 (by rw [h0]; rfl)
  have hc₁ne : pres₁.factors.remainder * Qr ≠ 0 := mul_ne_zero hrem₁ hQr
  have hc₀ne : unramifiedRegularInversion (normCharacters χg)
      (pres₂.factors.remainder * Qr) ≠ 0 := fun h0 =>
    mul_ne_zero hrem₂ hQr ((unramifiedRegularInversion (normCharacters χg)).injective
      (h0.trans (map_zero _).symm))
  have hc0v : ∀ y : Xg, (unramifiedRegularInversion (normCharacters χg)
      (pres₂.factors.remainder * Qr)).val y =
      pres₂.factors.remainder.val y⁻¹ * Qr.val y⁻¹ := fun _ => rfl
  have hc1v : ∀ y : Xg, (pres₁.factors.remainder * Qr).val y =
      pres₁.factors.remainder.val y * Qr.val y := fun _ => rfl
  suffices key : ∀ (p₀b : RationalOperatorContinuationData (Ωb A₀b) (Jb A₀b)) (D₀b : Set Xb),
      IsOpen D₀b → D₀b.Nonempty → D₀b ⊆ Ωb A₀b → ∀ (c₀b : Rb), c₀b ≠ 0 →
      ∀ (N₀b : Xb → V₀b A₀b →ₗ[ℂ] V₁b A₀b),
      IsPolynomialOperatorOn Set.univ (fun z => N₀b z.val) → IsClearing p₀b c₀b N₀b →
      (∀ y : Xb, c₀b.val y = pres₂.factors.remainder.val y⁻¹ * Qr.val y⁻¹) →
      ∀ (p₁b : RationalOperatorContinuationData (Ωb (A₀b).contragredient)
        (Jb (A₀b).contragredient)) (D₁b : Set Xb),
      IsOpen D₁b → D₁b.Nonempty → D₁b ⊆ Ωb (A₀b).contragredient → ∀ (c₁b : Rb), c₁b ≠ 0 →
      ∀ (N₁b : Xb → V₀b (A₀b).contragredient →ₗ[ℂ] V₁b (A₀b).contragredient),
      IsPolynomialOperatorOn Set.univ (fun z => N₁b z.val) → IsClearing p₁b c₁b N₁b →
      (∀ y : Xb, c₁b.val y = pres₁.factors.remainder.val y * Qr.val y) →
      ∃ (U : Set (unitaryUnramifiedCharacters (model).normCharacters)) (ε₁ : ℝ)
        (Gf : unitaryUnramifiedCharacters (model).normCharacters × ℝ → ℂ),
        IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₁ ∧ ContinuousOn Gf (U ×ˢ Set.Ico 0 ε₁) ∧
        ∀ x ∈ U, ∀ ε ∈ Set.Ioo 0 ε₁,
          Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) ≠ 0 →
          Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) ≠ 0 →
          ∀ A : Representatives a ha mu t,
            GlobalSynthesis.componentOrbitPoint a ha mu t A = twistAt x →
            Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹) *
              Qr.val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) *
              regularizedWeakIntertwiningFiber C n A hi v m ε = Gf (x, ε) by
    exact key p₀ D₀ hD₀ hne₀ hD₀Ω _ hc₀ne N₀ hN₀ hc0 hc0v p₁ D₁ hD₁ hne₁ hD₁Ω _ hc₁ne N₁ hN₁ hc1
      hc1v
  intro p₀b D₀b hD₀b hne₀b hD₀Ωb c₀b hc₀b N₀b hN₀b hcl₀b hc₀v p₁b D₁b hD₁b hne₁b hD₁Ωb c₁b hc₁b
    N₁b hN₁b hcl₁b hc₁v
  exact exists_localClearedForm_of_clearing C n hi Qr pres₁.factors.remainder
    pres₂.factors.remainder pres₁.factors.remainder_nonzero pres₂.factors.remainder_nonzero v m x₀
    p₀b D₀b hD₀b hne₀b hD₀Ωb c₀b hc₀b N₀b hN₀b hcl₀b hc₀v p₁b D₁b hD₁b hne₁b hD₁Ωb c₁b hc₁b
    N₁b hN₁b hcl₁b hc₁v
include hi in
set_option linter.unusedVariables false in
set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The reference clearing polynomial.** The product `Q` of the unitary root factors of the
dual pole data of the conjugated base object is nonzero, its square is bounded by the orbit
density in the twisting chart, and the density is `h · Q²` for a continuous function `h` on the
chart. -/
theorem exists_referencePole
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L)) :
    ∃ (qs : List (RationalUnitaryBasisPole Lg)) (Cr : ℝ)
      (hh : unitaryUnramifiedCharacters (model).normCharacters → ℂ),
      0 ≤ Cr ∧ rationalUnitaryPoleProduct Lg qs ≠ 0 ∧ Continuous hh ∧
      (∀ x, ‖(rationalUnitaryPoleProduct Lg qs).val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ ^ 2 ≤
        Cr * ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x)‖) ∧
      (∀ x, GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x) =
        hh x * (rationalUnitaryPoleProduct Lg qs).val (unitaryToUnramified Lg (Ψ x)⁻¹) ^ 2) := by
  obtain ⟨p₁, p₂, D₁, D₂, E, hD₁, hne₁, hD₁Ω, hD₂, hne₂, hD₂Ω, hE, hneE, hE₁, hE₂, hscalar⟩ :=
    exists_dualScalarContinuations C n A₀ hi
  obtain ⟨vv, ℓ, hℓ, pres₁, pres₂, qs, N₁, N₂, nn, dd, hreg, hdd, hfrac, -, -, -, -, hdvd,
      ⟨c, hc0, hc⟩, -⟩ := exists_dualPoleData C n A₀ hi Q hν hsrc p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂
    hD₂Ω hE hneE hE₁ hE₂ hscalar
  have hdom := rationalUnramifiedRegularFunctions_isDomain Lg hpg hLg
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  have hcP : 0 < plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact :=
    plancherelDensityConstant_pos i (r).cocharacter (Q t).compact (Q t).isCompact
      (RationalDynamicSource.rankOneGammaProduct_ne_top_of_isSplitTorus i (r).cocharacter (Q t).compact
        (Q t).isCompact hi.isSplitSubtorus.1)
  have hdens : ∀ x, GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x) =
      (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) *
        (nn.val (unitaryToUnramified Lg (Ψ x)⁻¹) / dd.val (unitaryToUnramified Lg (Ψ x)⁻¹)) :=
    fun x => (componentDensity_twistAt C n hi Q hν hsrc p₁ p₂ hD₁ hne₁ hD₁Ω hD₂ hne₂ hD₂Ω hE
      hneE hE₁ hE₂ hscalar vv ℓ hℓ hreg x).trans (congrArg (fun w => _ * w)
        (rationalUnitaryValue_eq Lg hLg hreg _ (hdd _) hfrac.symm))
  obtain ⟨qq, hqq⟩ := hdvd
  have hτc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters =>
      unitaryToUnramified Lg (Ψ x)⁻¹) :=
    (continuous_subtype_val.subtype_mk _).comp ((Ψ).continuous.inv)
  refine ⟨qs, c / plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact,
    fun x => (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) *
      qq.val (unitaryToUnramified Lg (Ψ x)⁻¹) / dd.val (unitaryToUnramified Lg (Ψ x)⁻¹),
    div_nonneg hc0 hcP.le, ?_, ?_, ?_, ?_⟩
  · change (qs.map (fun rr => rr.factor Lg)).prod ≠ 0
    apply List.prod_ne_zero
    intro h0
    obtain ⟨rr, -, hrr⟩ := List.mem_map.mp h0
    exact rr.factor_ne_zero Lg hLg hrr
  · exact (continuous_const.mul ((continuous_unramifiedRegularFunction _ qq).comp hτc)).div
      ((continuous_unramifiedRegularFunction _ dd).comp hτc) fun x => hdd _
  · intro x
    have hb := hc (Ψ x)⁻¹
    have hd := hdd (Ψ x)⁻¹
    rw [hdens x, norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hcP]
    have hdpos : 0 < ‖dd.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ := norm_pos_iff.mpr hd
    have e : c / plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact *
        (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact *
          (‖nn.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ /
            ‖dd.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖)) =
        c * ‖nn.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ /
          ‖dd.val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ := by
      field_simp
    rw [e, le_div_iff₀ hdpos]
    exact hb
  · intro x
    rw [hdens x, hqq]
    have hd := hdd (Ψ x)⁻¹
    change _ * (((rationalUnitaryPoleProduct Lg qs).val (unitaryToUnramified Lg (Ψ x)⁻¹)) ^ 2 *
      qq.val (unitaryToUnramified Lg (Ψ x)⁻¹) / dd.val (unitaryToUnramified Lg (Ψ x)⁻¹)) = _
    field_simp

set_option hygiene false in
local notation "g₀" => (compactPoint hP Kd n₀ : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg₀" => ((r).hom ≫ (G.innerIso g₀).hom)
set_option hygiene false in
local notation "Lg₀" => DynamicOppositeStandardIntertwining.parameterScheme χg₀
set_option hygiene false in
local notation "Ψ₀" => (characterRestrictEquiv (model) r).trans (unitaryConjugateEquiv (r).hom g₀)
set_option hygiene false in
local notation "Q₀" => rationalUnitaryPoleProduct Lg₀ qs₀
set_option hygiene false in
local notation "Ew" => ActualConjugateLeviV3.conjugateParameterIso (r).hom g₀ g
set_option hygiene false in
local notation "Qw" => rationalUnramifiedRegularFunctionsEquiv Ew Q₀

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))] in
/-- The regularizing modulus parameter has positive real values. -/
theorem modulusParameter_pos (χ₁ ψ₁ : (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G)
    (hψ₁ : Dynamic.centralizer ψ₁ = Dynamic.centralizer χ₁) (ε : ℝ)
    (y : rationalPoints (DynamicOppositeStandardIntertwining.parameterScheme χ₁)) :
    ∃ s : ℝ, 0 < s ∧ ((((modulusParameter χ₁ ψ₁ hψ₁ hG ε).val y : ℂˣ)) : ℂ) = s := by
  refine ⟨_, ?_, rfl⟩
  exact Real.rpow_pos_of_pos (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr (Units.ne_zero _))) ε

set_option hygiene false in
local notation "pε" ε:max => rationalUnramifiedCharacterRestrict (Ew).hom (zεn ε)⁻¹

include hi in
set_option linter.unusedVariables false in
set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The local factor of one Weyl element.** Let `Q₀` be the reference product of unitary root
factors for the compact lift `n₀`, with square bounded by the orbit density. Its transport to
the compact lift `n` gives, near every chart point `x₀`, an open `U`, an `ε₁ > 0`, a function
`G` continuous on `U × [0, ε₁)` and a continuous shifted factor `f` with `f(x, 0) = Q₀((Ψ₀ x)⁻¹)`
and `|Q₀((Ψ₀ x)⁻¹)| ≤ 2 |f(x, ε)|` for `ε ∈ [0, ε₁)`, such that wherever `Q₀((Ψ₀ x)⁻¹) ≠ 0`
the regularized Weyl fiber of every representative of the twist by `x` multiplied by
`Q₀((Ψ₀ x)⁻¹) f(x, ε)` is `G(x, ε)`. -/
theorem exists_localFactor (n₀ : C.Lift t q)
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (qs₀ : List (RationalUnitaryBasisPole Lg₀)) (Cr : ℝ) (hCr : 0 ≤ Cr) (hQ₀ : Q₀ ≠ 0)
    (hbound₀ : ∀ x : unitaryUnramifiedCharacters (model).normCharacters,
      ‖(Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹)‖ ^ 2 ≤
        Cr * ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x)‖)
    (v : Sections t) (m : levi q) (x₀ : unitaryUnramifiedCharacters (model).normCharacters) :
    ∃ (U : Set (unitaryUnramifiedCharacters (model).normCharacters)) (ε₁ : ℝ)
      (Gf f : unitaryUnramifiedCharacters (model).normCharacters × ℝ → ℂ),
      IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₁ ∧ ContinuousOn Gf (U ×ˢ Set.Ico 0 ε₁) ∧ Continuous f ∧
      (∀ x, f (x, 0) = (Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹)) ∧
      (∀ x, ∀ ε ∈ Set.Ico 0 ε₁,
        ‖(Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹)‖ ≤ 2 * ‖f (x, ε)‖) ∧
      ∀ x ∈ U, ∀ ε ∈ Set.Ioo 0 ε₁, (Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹) ≠ 0 →
        ∀ A : Representatives a ha mu t,
          GlobalSynthesis.componentOrbitPoint a ha mu t A = twistAt x →
          (Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹) * f (x, ε) *
            regularizedWeakIntertwiningFiber C n A hi v m ε = Gf (x, ε) := by
  -- the transported reference polynomial
  have hc : ∀ (g' : rationalPoints G) (x : unitaryUnramifiedCharacters (model).normCharacters),
      unitaryToUnramified (DynamicOppositeStandardIntertwining.parameterScheme
        ((r).hom ≫ (G.innerIso g').hom))
        (((characterRestrictEquiv (model) r).trans (unitaryConjugateEquiv (r).hom g')) x)⁻¹ =
      ActualConjugateLeviTwist.conjugateParameter (r).hom g'
        (unitaryParameter (r).hom (characterRestrictEquiv (model) r x)⁻¹) := by
    intro g' x
    apply Subtype.ext
    apply ContinuousMonoidHom.ext
    intro y
    rfl
  have hT1 : ∀ x, unitaryToUnramified Lg (Ψ x)⁻¹ =
      rationalUnramifiedCharacterTransport Ew (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹) := fun x =>
    (hc g x).trans ((ActualConjugateLeviV3.transport_conjugateParameter (r).hom g₀ g _).symm.trans
      (congrArg _ (hc g₀ x).symm))
  have hT2 : ∀ x, (Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹) =
      (Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹) := fun x =>
    (congrArg (Qw).val (hT1 x)).trans (rationalUnramifiedRegularFunctionsEquiv_val_transport Ew Q₀ _)
  have hQw : Qw ≠ 0 := fun h0 =>
    hQ₀ ((rationalUnramifiedRegularFunctionsEquiv Ew).injective (h0.trans (map_zero _).symm))
  have hboundw : ∀ x : unitaryUnramifiedCharacters (model).normCharacters,
      ‖(Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹)‖ ^ 2 ≤
        Cr * ‖GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x)‖ := fun x =>
    (congrArg (fun w => ‖w‖ ^ 2) (hT2 x)).trans_le (hbound₀ x)
  obtain ⟨U, ε₁, Gf, hUo, hx₀U, hε₁, hGf, hid⟩ :=
    exists_localClearedForm C n hi Q hν hsrc Qw hQw Cr hCr hboundw v m x₀
  -- the regularizing shift transported to the reference parameters
  have hz0' : zεn 0 = 1 := by
    rw [modulusParameter_zero, mul_one, map_one, map_one]
  have hzc : Continuous (fun ε : ℝ => zεn ε) :=
    continuous_const.mul (continuous_modulusParameter χg (C.presentation (oppositeIndex r')).hom
      (Pbar).centralizer_eq hG)
  have hu1 : unitaryParameter χg (unitaryConjugateParameter (r).hom g 1) = 1 := by
    rw [map_one, map_one]
  have hppos : ∀ ε : ℝ, ∀ y, ∃ s : ℝ, 0 < s ∧ ((((pε ε).val y : ℂˣ)) : ℂ) = s := by
    intro ε y
    obtain ⟨s, hs, hsv⟩ := modulusParameter_pos χg (C.presentation (oppositeIndex r')).hom
      (Pbar).centralizer_eq ε (rationalPoints.map (Ew).hom y)
    refine ⟨s⁻¹, inv_pos.mpr hs, ?_⟩
    change ((((zεn ε)⁻¹).val (rationalPoints.map (Ew).hom y) : ℂˣ) : ℂ) = _
    rw [hu1, one_mul]
    change ((((modulusParameter χg (C.presentation (oppositeIndex r')).hom (Pbar).centralizer_eq hG
      ε).val (rationalPoints.map (Ew).hom y))⁻¹ : ℂˣ) : ℂ) = _
    rw [Units.val_inv_eq_inv_val, hsv, Complex.ofReal_inv]
  have hfeq : ∀ x ε, (Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) =
      (Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹ * pε ε) := by
    intro x ε
    change (Q₀).val (rationalUnramifiedCharacterRestrict (Ew).hom
      (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹)) = _
    rw [map_mul, hT1 x, rationalUnramifiedCharacterRestrict_transport]
  have hcc : Continuous (fun ε : ℝ => rationalUnitaryPoleShiftConstant Lg₀ qs₀ (pε ε)) :=
    (continuous_rationalUnitaryPoleShiftConstant Lg₀ qs₀).comp
      ((rationalUnramifiedCharacterRestrict (Ew).hom).continuous.comp hzc.inv)
  have hc0 : rationalUnitaryPoleShiftConstant Lg₀ qs₀ (pε 0) = 1 := by
    rw [hz0', inv_one, map_one, rationalUnitaryPoleShiftConstant_one]
  obtain ⟨ε₂, hε₂, hball⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hcc continuous_const).mem_nhds
    (show (0 : ℝ) ∈ {ε : ℝ | rationalUnitaryPoleShiftConstant Lg₀ qs₀ (pε ε) < 2} by
      change rationalUnitaryPoleShiftConstant Lg₀ qs₀ (pε 0) < 2
      rw [hc0]
      norm_num))
  have hτc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters =>
      unitaryToUnramified Lg (Ψ x)⁻¹) :=
    (continuous_subtype_val.subtype_mk _).comp ((Ψ).continuous.inv)
  have hratio : ∀ x, ∀ ε ∈ Set.Ico 0 (min ε₁ ε₂),
      ‖(Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹)‖ ≤
        2 * ‖(Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹)‖ := by
    intro x ε hε
    have hsh := norm_rationalUnitaryPoleProduct_le_shift Lg₀ qs₀ (Ψ₀ x)⁻¹ (pε ε) (hppos ε)
    have hlt : rationalUnitaryPoleShiftConstant Lg₀ qs₀ (pε ε) < 2 := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hε.1]
      exact lt_of_lt_of_le hε.2 (min_le_right _ _))
    rw [hfeq x ε]
    exact hsh.trans (mul_le_mul_of_nonneg_right hlt.le (norm_nonneg _))
  refine ⟨U, min ε₁ ε₂, Gf, fun p => (Qw).val (unitaryToUnramified Lg (Ψ p.1)⁻¹ * (zεn p.2)⁻¹),
    hUo, hx₀U, lt_min hε₁ hε₂,
    hGf.mono (Set.prod_mono le_rfl (Set.Ico_subset_Ico_right (min_le_left _ _))),
    (continuous_unramifiedRegularFunction _ _).comp
      ((hτc.comp continuous_fst).mul (hzc.comp continuous_snd).inv), ?_, hratio, ?_⟩
  · intro x
    change (Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn 0)⁻¹) = _
    rw [hz0', inv_one, mul_one]
    exact hT2 x
  · intro x hx ε hε hQ A hA
    have hr := hratio x ε ⟨hε.1.le, hε.2⟩
    have hf : (Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) ≠ 0 := by
      intro h0
      rw [h0, norm_zero, mul_zero] at hr
      exact hQ (norm_le_zero_iff.mp hr)
    have h := hid x hx ε ⟨hε.1, lt_of_lt_of_le hε.2 (min_le_left _ _)⟩
      (fun h0 => hQ ((hT2 x).symm.trans h0)) hf A hA
    exact (congrArg (fun c => c * (Qw).val (unitaryToUnramified Lg (Ψ x)⁻¹ * (zεn ε)⁻¹) *
      regularizedWeakIntertwiningFiber C n A hi v m ε) (hT2 x)).symm.trans h


include hi in
set_option linter.unusedVariables false in
set_option maxHeartbeats 6400000 in
set_option backward.isDefEq.respectTransparency.types false in
/-- **The reference chart data.** For a reference compact lift `n₀` there are continuous
functions `ℓ` and `h` on the unitary characters such that `ℓ` is nonzero almost everywhere after
every translation, the orbit density at the twist by `x` is `h(x) ℓ(x)²`, and for every compact
lift `n` and every chart point `x₀` the local factor of `exists_localFactor` exists with
`f(x, 0) = ℓ(x)`, the identity being stated for the regularized intertwining term at the twist
by `x`. -/
theorem exists_referenceChart [∀ p, IsAffine (T p).X.left]
    [∀ p, (rationalPoints.map (a p)).range.Normal]
    (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex) (n₀ : C.Lift t q)
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (v : Sections t) (m : levi q) :
    ∃ ℓx hh : unitaryUnramifiedCharacters (model).normCharacters → ℂ,
      Continuous ℓx ∧
      (∀ s, ∀ᵐ y ∂SourceMeasure.unitaryCharacterHaar (model) (a t.1) (ha t.1) (hindex t.1),
        ℓx (s * y) ≠ 0) ∧
      Continuous hh ∧
      (∀ x, GlobalForm.componentDensity hG a ha mu C.presentation Q t (twistAt x) =
        hh x * ℓx x ^ 2) ∧
      ∀ (n' : C.Lift t q) (x₀ : unitaryUnramifiedCharacters (model).normCharacters),
        ∃ (U : Set (unitaryUnramifiedCharacters (model).normCharacters)) (ε₁ : ℝ)
          (Gf f : unitaryUnramifiedCharacters (model).normCharacters × ℝ → ℂ),
          IsOpen U ∧ x₀ ∈ U ∧ 0 < ε₁ ∧ ContinuousOn Gf (U ×ˢ Set.Ico 0 ε₁) ∧ Continuous f ∧
          (∀ x, f (x, 0) = ℓx x) ∧ (∀ x, ∀ ε ∈ Set.Ico 0 ε₁, ‖ℓx x‖ ≤ 2 * ‖f (x, ε)‖) ∧
          ∀ x ∈ U, ∀ ε ∈ Set.Ioo 0 ε₁, ℓx x ≠ 0 →
            ℓx x * f (x, ε) *
                commonLeviRegularizedWeakIntertwiningTerm C hi n' v m (twistAt x) ε =
              Gf (x, ε) := by
  obtain ⟨qs₀, Cr, hh, hCr, hQ₀, hhc, hbound₀, hdens⟩ := exists_referencePole C n₀ hi Q hν hsrc
  have hτc : Continuous (fun x : unitaryUnramifiedCharacters (model).normCharacters =>
      unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹) :=
    (continuous_subtype_val.subtype_mk _).comp ((Ψ₀).continuous.inv)
  refine ⟨fun x => (Q₀).val (unitaryToUnramified Lg₀ (Ψ₀ x)⁻¹), hh,
    (continuous_unramifiedRegularFunction _ _).comp hτc, ?_, hhc, hdens, ?_⟩
  · intro s
    exact ae_ne_zero_inv_translate
      (SourceMeasure.unitaryCharacterHaar (model) (a t.1) (ha t.1) (hindex t.1)) Ψ₀
      (rationalUnitaryRegularRestriction Lg₀ Q₀)
      (fun ν _ => ae_rationalUnitaryRegularRestriction_ne_zero Lg₀
        (DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive χg₀ hG) ν Q₀ hQ₀) s
  · intro n' x₀
    obtain ⟨U, ε₁, Gf, f, hUo, hx₀U, hε₁, hGf, hfc, hf0, hbd, hid⟩ :=
      exists_localFactor C n' hi Q n₀ hν hsrc qs₀ Cr hCr hQ₀ hbound₀ v m x₀
    refine ⟨U, ε₁, Gf, f, hUo, hx₀U, hε₁, hGf, hfc, hf0, hbd, ?_⟩
    intro x hx ε hε hne
    exact hid x hx ε hε hne _
      (Classical.choose_spec (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t (twistAt x)))

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
