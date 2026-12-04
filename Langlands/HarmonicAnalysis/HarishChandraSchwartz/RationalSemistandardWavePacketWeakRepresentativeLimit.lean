import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakCompactEvaluation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakComparisonComposition
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularGerm
import Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof
import Langlands.Representation.Plancherel.RationalUnitaryRegularConull

/-! # The right limit on an actual regular inducing representative -/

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
open DynamicOppositeStandardIntertwining (normCharacters radical_isClosed)
open ActualCommonLeviCoherence (ParabolicPresentation fiber)
open ActualCommonLeviCompactTensor (compactTensorEquiv)
open ActualCommonLeviV3 (UnitaryComparisonFamily unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open UnramifiedOperatorFamily
open Langlands.Induction

open private oppositeIndex
  oppositeParabolic comparedOppositeValue regularizedWeakIntertwiningFiber
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm
open private pairFullDomain_continuation
  from Langlands.Representation.Plancherel.ActualOppositeFullDomainContinuationProof

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeStandardIntertwining.centralizerClosedImmersion
  DynamicOppositeStandardIntertwining.centralizerAffine
  DynamicOppositeStandardIntertwining.dynamicOppositeStandardIntertwiningTopologicalSpace2
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicCommonLeviContinuation.radicalMeasurable
  DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable
  DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.leviLocallyCompact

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

/-- The source scalar `γ c²` is the Plancherel density constant divided by
the source gamma, with all constants evaluated at the same compact. -/
theorem gammaReal_mul_cReal_sq {p : SemistandardSpectralIndex i}
    (r : CocharacterPresentation hG p) (L : OpenSubgroup (rationalPoints G))
    (hL : IsCompact (L : Set (rationalPoints G))) :
    SourceConstants.gammaReal r L hL * (SourceConstants.cReal r L hL) ^ 2 =
      (SourceConstants.gammaReal r L hL)⁻¹ *
        RationalPlancherelDensity.plancherelDensityConstant i r.cocharacter L hL := by
  let gam := SourceConstants.gammaReal r L hL
  let c := (RationalDynamicSource.rankOneGammaProduct i r.cocharacter L hL).toReal
  have hgam : gam ≠ 0 := (SourceConstants.gammaReal_pos r L hL).ne'
  have hc : SourceConstants.cReal r L hL = gam⁻¹ * c := by
    unfold SourceConstants.cReal RationalDynamicSource.plancherelConstantReal
      RationalDynamicSource.plancherelConstant
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv]
    rfl
  change gam * (SourceConstants.cReal r L hL) ^ 2 = gam⁻¹ * c ^ 2
  rw [hc]
  calc
    gam * (gam⁻¹ * c) ^ 2 = (gam * (gam⁻¹) ^ 2) * c ^ 2 := by ring
    _ = gam⁻¹ * c ^ 2 := congrArg (· * c ^ 2) (by
      rw [pow_two, ← mul_assoc, mul_inv_cancel₀ hgam, one_mul])

set_option hygiene false in
local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
set_option hygiene false in
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t) (hi : IsMaximalSplitTorus i)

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
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "zg" => unitaryConjugateParameter (r).hom g 1
set_option hygiene false in
local notation "z" => unitaryParameter χg zg
set_option hygiene false in
local notation "Bg" => conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "Pbar" => oppositeParabolic C n
set_option hygiene false in
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
set_option hygiene false in
local notation "E" => WeylComparison.targetFiberEquiv r r' (d t.1) (d q) hP n A.val.obj
set_option hygiene false in
local notation "hAnchor" => conjugateAnchor_eq hP K n (r).hom (r).levi_eq
set_option hygiene false in
local notation "hδ" => squaredModulus_of_centralSplitTorusCharacter χg i
  (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq
  (r').cocharacter (P').centralizer_eq centralSplitTorusCharacter hG hi

set_option hygiene false in
local notation "hδ'" => squaredModulus_of_centralSplitTorusCharacter χg i
  (r').cocharacter (P').centralizer_eq (C.presentation (oppositeIndex r')).cocharacter
  (Pbar).centralizer_eq centralSplitTorusCharacter hG hi
set_option hygiene false in
local notation "Domain" => pairFullDomainRegion χg K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
set_option hygiene false in
local notation "ReverseDomain" => pairFullDomainRegion χg K hK
  (P').cocharacter (P').centralizer_eq (Pbar).cocharacter
set_option hygiene false in
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
set_option hygiene false in
local notation "ReverseOperator" => DynamicCommonLeviCompact.compactFamily χg hG K hK
  (P').cocharacter (P').centralizer_eq (P').iwasawa
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa hδ'
set_option hygiene false in
local notation "DualPicture" =>
  CompactInductionPicture (commonDecomposition χg (P').cocharacter (P').centralizer_eq)
    K (Bg).contragredient

private def targetLeviPoint (m : levi q) : DynamicOppositeStandardIntertwining.levi χg :=
  ⟨m.val, by
    change m.val ∈ (Dynamic.centralizer χg).rationalPointSubgroup
    rw [← ((r').levi_eq.symm.trans (P').centralizer_eq)]
    exact m.property⟩

/-- The auxiliary presentation of the opposite index has exactly the
opposite rational parabolic and radical of the target presentation. -/
theorem oppositeIndex_pointSubgroups :
    DynamicOppositeStandardIntertwining.parabolic (Pbar).cocharacter =
        DynamicOppositeStandardIntertwining.oppositeParabolic (P').cocharacter ∧
      DynamicOppositeStandardIntertwining.radical (Pbar).cocharacter =
        DynamicOppositeStandardIntertwining.oppositeRadical (P').cocharacter := by
  let rbar := C.presentation (oppositeIndex r')
  have hParabolic : Dynamic.parabolic rbar.hom =
      Dynamic.parabolic (Dynamic.inverseCocharacter (r').hom) := by
    rw [← groupHom_neg_cocharacter_comp r']
    exact rbar.parabolic_eq
  have hRadical : Dynamic.unipotent rbar.hom =
      Dynamic.unipotent (Dynamic.inverseCocharacter (r').hom) := by
    rw [← groupHom_neg_cocharacter_comp r']
    exact rbar.radical_eq
  exact ⟨congrArg (fun L : SubgroupFunctor G => L.rationalPointSubgroup) hParabolic,
    congrArg (fun L : SubgroupFunctor G => L.rationalPointSubgroup) hRadical⟩

private theorem compactTargetEval_eq_constantTermWeylFiber
    (U : UnitaryComparisonFamily χg Bg (Pbar).cocharacter (Pbar).centralizer_eq
      (P').cocharacter (P').centralizer_eq)
    (v : Sections t) (m : levi q)
    (hAt : U zg (comparedOppositeValue C n A v) = (E).symm (C.fiberComparison t q n A (v.val A))) :
    compactOppositeCoefficientAt χg K P' Bg (targetLeviPoint C n m)
      (compactTensorEquiv χg hG K hK (P').cocharacter (P').centralizer_eq (P').iwasawa
        Bg z (U zg (comparedOppositeValue C n A v))) =
      constantTermWeylFiber C n v A (1, 1) m := by
  let w := comparedOppositeValue C n A v
  let m₀ := targetLeviPoint C n m
  let m₁ := conjugationEquiv 1 (CoefficientFiber.leviMembership χg hAnchor) m
  let T := compactTensorEquiv χg hG K hK (P').cocharacter (P').centralizer_eq (P').iwasawa Bg z
  let e (x : DynamicOppositeStandardIntertwining.levi χg) :=
    compactOppositeCoefficientAt χg K P' Bg x
  have hm : m₁ = m₀ := by
    apply Subtype.ext
    change (1 : rationalPoints G)⁻¹ * m.val * 1 = m.val
    simp
  have hpoint : (E) (U zg w) = C.fiberComparison t q n A (v.val A) :=
    (congrArg E hAt).trans ((E).apply_symm_apply _)
  let evaluate (x : orbitFiber (conjugateBase hP K n A.val)) : ℂ :=
    leviCoefficientAt (conjugateBase hP K n A.val) x (1, 1) m
  have h := coefficientTensorMap_targetFiberEquiv_eval r r' (d t.1) (d q)
    hP n (C.sameCompact t.1 q) A.val.obj (U zg w) m
  have hEval : evaluate ((E) (U zg w)) = e m₁ (T (U zg w)) := h
  exact (congrArg (fun x => e x (T (U zg w))) hm).symm.trans
    (hEval.symm.trans (congrArg evaluate hpoint))

set_option maxHeartbeats 6400000 in
/-- At a regular parameter the right limit of the density-free Weyl term on
the representative is the normalized Weyl coefficient, scaled by the
dual round-trip scalar divided by the source gamma. -/
theorem tendsto_regularizedWeakIntertwiningFiber_of_regularGerm
    (p₀ : RationalOperatorContinuationData (Domain Bg) (Operator Bg))
    (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient))
    (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
      (ReverseOperator (Bg).contragredient))
    (u : DualPicture) (ℓ : DualPicture →ₗ[ℂ] ℂ) (hℓ : ℓ u = 1)
    (h₀ : z ∈ p₀.regularRegion) (h₁ : z⁻¹ ∈ p₁.regularRegion) (h₂ : z⁻¹ ∈ p₂.regularRegion)
    (v : Sections t) (m : levi q) :
    Tendsto (regularizedWeakIntertwiningFiber C n A hi v m) (𝓝[>] 0)
      (𝓝 (((SourceConstants.gammaReal r K hK : ℂ)⁻¹ *
        p₂.continuedCompositeScalar p₁ u ℓ ⟨z⁻¹, h₂, h₁⟩) *
        constantTermWeylFiber C n v A (1, 1) m)) := by
  obtain ⟨D, U, hU, hAt⟩ := exists_normalizedOppositeToTarget C n A
  obtain ⟨p, pDual, ⟨s⟩, hDense, _, hRegular, _, _, _⟩ := hU
  let w := comparedOppositeValue C n A v
  let m₀ := targetLeviPoint C n m
  let gam : ℂ := SourceConstants.gammaReal r K hK
  let j := p₂.continuedCompositeScalar p₁ u ℓ ⟨z⁻¹, h₂, h₁⟩
  let T := compactTensorEquiv χg hG K hK (P').cocharacter (P').centralizer_eq (P').iwasawa Bg z
  let e := compactOppositeCoefficientAt χg K P' Bg m₀
  have hvalue : e (T (U zg w)) = constantTermWeylFiber C n v A (1, 1) m :=
    compactTargetEval_eq_constantTermWeylFiber C n A U v m (hAt v)
  have h := tendsto_oppositeCoefficient_of_regularGerm χg hG K hK Pbar P' hδ hδ' Bg
    p pDual s U hDense hRegular p₀ p₁ p₂ u ℓ hℓ zg h₀ h₁ h₂ w m₀
  have hlim := (tendsto_const_nhds (x := gam⁻¹)).mul h
  have heq : gam⁻¹ * (j * e (T (U zg w))) =
      (gam⁻¹ * j) * constantTermWeylFiber C n v A (1, 1) m :=
    (mul_assoc _ _ _).symm.trans (congrArg (fun y : ℂ => (gam⁻¹ * j) * y) hvalue)
  have hchange := congrArg (fun c : ℂ =>
    Tendsto (regularizedWeakIntertwiningFiber C n A hi v m) (𝓝[>] 0) (𝓝 c)) heq
  exact Eq.mp hchange hlim

set_option maxHeartbeats 6400000 in
/-- The certified comparison produces full-domain continuations of the
forward operator and of both operators of the dual round trip. -/
theorem exists_regularizedWeakRepresentativeContinuations :
    Nonempty (RationalOperatorContinuationData (Domain Bg) (Operator Bg)) ∧
      Nonempty (RationalOperatorContinuationData (Domain (Bg).contragredient)
        (Operator (Bg).contragredient)) ∧
      Nonempty (RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
        (ReverseOperator (Bg).contragredient)) ∧
      (Domain Bg).Nonempty ∧ (Domain (Bg).contragredient).Nonempty ∧
        (ReverseDomain (Bg).contragredient).Nonempty := by
  obtain ⟨D, _, hU, _⟩ := exists_normalizedOppositeToTarget C n A
  obtain ⟨p, pDual, ⟨s⟩, _, _, _, _, _, _⟩ := hU
  obtain ⟨_, j, hj, _⟩ := D.splitCenter
  let hcof := compactOpenCofinal_of_nonarchimedean (DynamicOppositeStandardIntertwining.levi χg)
  have hadm : (Bg).contragredient.IsAdmissible :=
    (SmoothRep.isAdmissible_contragredient_iff hcof Bg).mpr D.squareIntegrable.1
  have hirr : (Bg).contragredient.IsIrreducible :=
    (SmoothRep.isIrreducible_contragredient_iff hcof Bg D.squareIntegrable.1).mpr D.irreducible
  obtain ⟨p₀⟩ := pairFullDomain_continuation χg hG K hK (Pbar).cocharacter (Pbar).centralizer_eq
    (Pbar).iwasawa (P').cocharacter (P').centralizer_eq (P').iwasawa Bg hj
    D.squareIntegrable.1 D.irreducible p
  obtain ⟨p₁⟩ := pairFullDomain_continuation χg hG K hK (Pbar).cocharacter (Pbar).centralizer_eq
    (Pbar).iwasawa (P').cocharacter (P').centralizer_eq (P').iwasawa (Bg).contragredient hj
    hadm hirr s.forwardDual
  obtain ⟨p₂⟩ := pairFullDomain_continuation χg hG K hK (P').cocharacter (P').centralizer_eq
    (P').iwasawa (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa (Bg).contragredient hj
    hadm hirr pDual
  exact ⟨⟨p₀⟩, ⟨p₁⟩, ⟨p₂⟩, p.nonempty_region.mono p.converges,
    s.forwardDual.nonempty_region.mono s.forwardDual.converges,
    pDual.nonempty_region.mono pDual.converges⟩

set_option hygiene false in
local notation "Xu" => unitaryUnramifiedCharacters (normCharacters χg)

/-- In a fixed inducing chart the three full-domain presentations have one common
open conull set of simultaneously regular unitary parameters. -/
theorem exists_regularizedWeakOpenConullChart (meas : Measure Xu) [meas.IsHaarMeasure] :
    ∃ (p₀ : RationalOperatorContinuationData (Domain Bg) (Operator Bg))
      (p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
        (Operator (Bg).contragredient))
      (p₂ : RationalOperatorContinuationData (ReverseDomain (Bg).contragredient)
        (ReverseOperator (Bg).contragredient)) (R : Set Xu),
      IsOpen R ∧ (∀ᵐ y ∂meas, y ∈ R) ∧
        ∀ x ∈ R, unitaryParameter χg x ∈ p₀.regularRegion ∧
          (unitaryParameter χg x)⁻¹ ∈ p₁.regularRegion ∧ (unitaryParameter χg x)⁻¹ ∈ p₂.regularRegion := by
  obtain ⟨⟨p₀⟩, ⟨p₁⟩, ⟨p₂⟩, hne₀, hne₁, hne₂⟩ :=
    exists_regularizedWeakRepresentativeContinuations C n A hi
  let H := DynamicOppositeStandardIntertwining.parameterScheme χg
  have hH := DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive χg hG
  let R : Set Xu := (unitaryParameter χg) ⁻¹' p₀.regularRegion ∩
    (fun x => (unitaryParameter χg x)⁻¹) ⁻¹' (p₁.regularRegion ∩ p₂.regularRegion)
  have hparam : Continuous (unitaryParameter χg) :=
    continuous_subtype_val.subtype_mk fun x => x.property.1
  have h₀ := ae_continuation_regularRegion H hH meas p₀ hne₀
  have h₁ := ae_continuation_regularRegion_inv H hH meas p₁ hne₁
  have h₂ := ae_continuation_regularRegion_inv H hH meas p₂ hne₂
  exact ⟨p₀, p₁, p₂, R, (p₀.regularRegion_isOpen.preimage hparam).inter
      ((p₁.regularRegion_isOpen.inter p₂.regularRegion_isOpen).preimage hparam.inv),
    h₀.and (h₁.and h₂), fun _ hx => hx⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
