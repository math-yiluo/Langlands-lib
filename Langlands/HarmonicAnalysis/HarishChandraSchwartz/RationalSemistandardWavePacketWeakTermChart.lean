import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakTermVector
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakClearedOperator

/-! # The regularized Weyl coefficient from a chart base change -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open ActualCommonLeviCoherence
open ActualCommonLeviV3 (UnitaryComparisonFamily)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open ActualParabolicTranslation (conjugatePresentation)
open ActualParabolicUnitaryTranslation (ofCommonLevi unitaryTranslation)
open ActualConjugateLeviCoherence (LeviNormalization)

open private oppositeIndex oppositeLift oppositeParabolic comparedOppositeValue
  regularizedWeakIntertwiningFiber oppositeCoefficient modulusParameter
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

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
  {mu : ∀ p, Measure (levi p ⧸ (chosenLeviModel p).splitCenter (a p))}
  [∀ p, (mu p).IsHaarMeasure]
  {d : ∀ p : SemistandardSpectralIndex i, CompactData p}
  (C : WeylSectionComparisonData.{u, uV} a ha mu d hG)

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "hK" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "nK" => compactPoint hP K n
set_option hygiene false in
local notation "g" => (nK : rationalPoints G)
set_option hygiene false in
local notation "χ" => (r).hom
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => (χ ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter χ g 1
set_option hygiene false in
local notation "B" => WeylComparison.dynamicInducing r A.val.obj
set_option hygiene false in
local notation "Bg" => conjugateRepresentation χ g B
set_option hygiene false in
local notation "π" => base a ha mu t
set_option hygiene false in
local notation "Dg" => conjugateNormalization
  (representativeNormalization (chosenLeviModel t.1) r π (C.normalization t) A) g
set_option hygiene false in
local notation "hKK" => RationalDynamicSource.conjugateCompact_eq_self g K (nK).property
set_option hygiene false in
local notation "P₀" => WeylComparison.sourceParabolic r (d t.1)
set_option hygiene false in
local notation "Pg" => conjugatePresentation χ g K K hKK P₀
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "E" => WeylComparison.targetFiberEquiv r r' (d t.1) (d q) hP n A.val.obj
set_option hygiene false in
local notation "F₀" => WeylComparison.sourceFiberEquiv r (d t.1) A.val.obj

set_option hygiene false in
local notation "qbar" => oppositeIndex (C.presentation q)
set_option hygiene false in
local notation "nbar" => oppositeLift C n
set_option hygiene false in
local notation "BgOf" A:max => conjugateRepresentation χ g (WeylComparison.dynamicInducing r (A).val.obj)

set_option hygiene false in
local notation "rbar" => C.presentation qbar
set_option hygiene false in
local notation "gb" => (compactPoint hP K nbar : rationalPoints G)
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
  (conjugateUnitaryCoordinates (chosenLeviModel t.1) (chosenLeviModel qbar) hP K nbar).symm z
set_option hygiene false in
local notation "Tbar" => C.fiberComparison t qbar nbar

set_option hygiene false in
local notation "P₁b" => WeylComparison.targetParabolic r rbar (d t.1) (d qbar) hP nbar
  (C.sameCompact t.1 qbar)

set_option hygiene false in
local notation "A₀b" => conjugateRepresentation χ gb
  (WeylComparison.dynamicInducing r (baseRepresentative (chosenLeviModel t.1) π).val.obj)
set_option hygiene false in
local notation "P'c" => (@ActualCommonLeviCoherence.ParabolicPresentation.cocharacter _ _ _ _ _ χgb K P')
set_option hygiene false in
local notation "P'z" => (@ActualCommonLeviCoherence.ParabolicPresentation.centralizer_eq _ _ _ _ _ χgb K P')
set_option hygiene false in
local notation "P'i" => (@ActualCommonLeviCoherence.ParabolicPresentation.iwasawa _ _ _ _ _ χgb K P')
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
local notation "Ωb" A:max => DynamicCommonLeviComposition.pairFullDomainRegion χgb K hK (P₁b).cocharacter
  (P₁b).centralizer_eq P'c A
set_option hygiene false in
local notation "Jb" A:max => DynamicCommonLeviCompact.compactFamily χgb hG K hK (P₁b).cocharacter
  (P₁b).centralizer_eq (P₁b).iwasawa P'c P'z P'i hδb A
set_option hygiene false in
local notation "V₀b" A:max => CompactInductionPicture
  (DynamicCommonLeviComposition.commonDecomposition χgb (P₁b).cocharacter (P₁b).centralizer_eq) K A
set_option hygiene false in
local notation "V₁b" A:max => CompactInductionPicture
  (DynamicCommonLeviComposition.commonDecomposition χgb P'c P'z) K A

set_option maxHeartbeats 1600000 in
/-- **The regularized Weyl fiber in the opposite presentation.** The regularized Weyl fiber of a
representative `A` is `γ⁻¹` times the opposite coefficient written with the compact lift of the
opposite comparison. Both presentations of the compact lift point are definitionally equal. -/
theorem regularizedWeakIntertwiningFiber_eq_opposite (hi : IsMaximalSplitTorus i)
    {A : UnitaryOrbitRepresentative (chosenLeviModel t.1).normCharacters π} (v : Sections t)
    (m : levi q) (ε : ℝ) :
    regularizedWeakIntertwiningFiber C n A hi v m ε =
      (SourceConstants.gammaReal r K hK : ℂ)⁻¹ *
        oppositeCoefficient χgb hG K hK P₁b P' hδb (DynGb A) (pUgb (zgb 1)) (zεb ε)
          (comparedOppositeValue C n A v) (mχb m) := by
  rfl

set_option hygiene false in
local notation "τb" z:max => pUgb (zgb (1 * dynamicParameter (chosenLeviModel t.1) r (zsb z)))
set_option hygiene false in
local notation "Wvec" z:max => (targetChartEquivAt (chosenLeviModel t.1) (chosenLeviModel qbar)
    (d t.1) (d qbar) hP nbar π r rbar (C.sameCompact t.1 qbar) 1).symm
  ((parameterFiberCompactEquiv (chosenLeviModel qbar) (d qbar) (conjugateBase hP K nbar π) z)
    ((productInducedCoefficientTransport (decomposition qbar) (isClosed_radical qbar)
        (conjugateParameterInducingEquiv (chosenLeviModel t.1) (chosenLeviModel qbar) hP K nbar π z))
      (Tbar (Az (zsb z)) (v.val (Az (zsb z))))))

set_option maxHeartbeats 1600000 in
/-- **The regularized Weyl fiber from clearing presentations.** Let `A` be isomorphic to the
literal twist `Az (zsb z)` of the target coordinate `z`, and let `τ` be the conjugated unitary
parameter of that twist. Let `c₀ • num = den • N₀` and `c₁ • num = den • N₁` be clearing
presentations of full-domain continuations of the forward integrals, from the opposite parabolic
to the target parabolic, on the conjugated base object and on its contragredient. Wherever
`c₀(τ zε)` and `c₁(τ⁻¹)` are nonzero, the regularized Weyl fiber of `A` is
`γ⁻¹ τ(m) (c₀(τ zε) c₁(τ⁻¹))⁻¹` times the compact coefficient of `N₀(τ zε) ⊗ N₁(τ⁻¹)` applied
to the base target chart of the target compact picture of the opposite comparison of `v` at the
literal twist. -/
theorem regularizedWeakIntertwiningFiber_eq_cleared (hi : IsMaximalSplitTorus i)
    {A : UnitaryOrbitRepresentative (chosenLeviModel t.1).normCharacters π}
    (v : smoothOrbitSections (chosenLeviModel t.1) (d t.1) π) (m : levi q) (ε : ℝ)
    (z : Fin (rationalImageRank (chosenLeviModel qbar).scheme) → Circle)
    (e : (Az (zsb z)).val.obj.representation.Equiv A.val.obj.representation)
    (Etw : (TwGb (Az (zsb z)) (zgb 1)).representation.Equiv (TwGb A (zgb 1)).representation)
    (hone : (DynamicOppositeStandardIntertwining.parameterTransport χgb
      (pUgb (zgb 1))).val.toMonoidHom = 1)
    (p₀ : UnramifiedOperatorFamily.RationalOperatorContinuationData (Ωb A₀b) (Jb A₀b))
    {D₀ : Set Xb} (hD₀ : IsOpen D₀) (hne₀ : D₀.Nonempty) (hD₀Ω : D₀ ⊆ Ωb A₀b)
    (c₀ : Rb) (hc₀ : c₀ ≠ 0) (N₀ : Xb → V₀b A₀b →ₗ[ℂ] V₁b A₀b)
    (hN₀ : UnramifiedOperatorFamily.IsPolynomialOperatorOn Set.univ (fun z => N₀ z.val))
    (hclear₀ : UnramifiedOperatorFamily.IsClearing p₀ c₀ N₀)
    (p₁ : UnramifiedOperatorFamily.RationalOperatorContinuationData (Ωb (A₀b).contragredient) (Jb (A₀b).contragredient))
    {D₁ : Set Xb} (hD₁ : IsOpen D₁) (hne₁ : D₁.Nonempty) (hD₁Ω : D₁ ⊆ Ωb (A₀b).contragredient)
    (c₁ : Rb) (hc₁ : c₁ ≠ 0)
    (N₁ : Xb → V₀b (A₀b).contragredient →ₗ[ℂ] V₁b (A₀b).contragredient)
    (hN₁ : UnramifiedOperatorFamily.IsPolynomialOperatorOn Set.univ (fun z => N₁ z.val))
    (hclear₁ : UnramifiedOperatorFamily.IsClearing p₁ c₁ N₁)
    (hy : c₀.val (pUgb (zgb (1 * dynamicParameter (chosenLeviModel t.1) r (zsb z))) * zεb ε) ≠ 0)
    (hz : c₁.val ((pUgb (zgb (1 * dynamicParameter (chosenLeviModel t.1) r (zsb z))))⁻¹ *
      (pUgb (zgb 1))⁻¹) ≠ 0) :
    regularizedWeakIntertwiningFiber C n A hi v m ε =
      (SourceConstants.gammaReal r K hK : ℂ)⁻¹ *
        (((DynamicOppositeStandardIntertwining.parameterTransport χgb (τb z)).val (mχb m) : ℂ) *
          (((c₀.val (τb z * zεb ε))⁻¹ * (c₁.val ((τb z)⁻¹ * (pUgb (zgb 1))⁻¹))⁻¹) *
            compactOppositeCoefficientAt χgb K P' A₀b (mχb m)
              (TensorProduct.map (N₀ (τb z * zεb ε)) (N₁ ((τb z)⁻¹ * (pUgb (zgb 1))⁻¹))
                (Wvec z)))) := by
  have h1 := regularizedWeakIntertwiningFiber_eq_opposite C n hi (A := A) v m ε
  have hw := unitaryChart_comparedOppositeValue C n v z e Etw hone
  have h2 := oppositeCoefficient_eq_of_unitaryChart χgb hG K hK P₁b P' hδb (A := A₀b)
    _ _ p₀ hD₀ hne₀ hD₀Ω
    c₀ hc₀ N₀ hN₀ hclear₀ p₁ hD₁ hne₁ hD₁Ω c₁ hc₁ N₁ hN₁ hclear₁ (zgb 1) (zεb ε)
    _ _ hw hy hz (mχb m)
  exact h1.trans (congrArg (fun c => (SourceConstants.gammaReal r K hK : ℂ)⁻¹ * c)
    h2)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
