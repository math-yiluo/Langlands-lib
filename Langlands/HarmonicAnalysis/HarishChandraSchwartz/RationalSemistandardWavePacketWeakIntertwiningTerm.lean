import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRegularization
import Langlands.Representation.Plancherel.DynamicCommonLeviSquaredModulus
import Langlands.Representation.Plancherel.ParabolicLeviLogarithmBounds
import Langlands.Representation.Twist.RealPower

/-! # The Weyl coefficient of the regularized weak integral -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types true

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.Induction

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition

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

set_option hygiene false in
local notation "Cochar" => (Gm (Spec (CommRingCat.of F))).toGrp ⟶ G

section Operators

open DynamicOppositeStandardIntertwining

local notation "dynamicLevi" => DynamicOppositeStandardIntertwining.levi
local notation "dynamicRadical" => DynamicOppositeStandardIntertwining.radical
local notation "dynamicParabolic" => DynamicOppositeStandardIntertwining.parabolic

variable (χ ψ : Cochar) (hψ : Dynamic.centralizer ψ = Dynamic.centralizer χ)

/-- The positive Levi character of the source parabolic raised to the regularizing power.
The determinant formula makes this a character of the unramified parameter group. -/
private def modulusParameter (hG : IsConnectedReductive G) (ε : ℝ) :
    unramifiedCharacters (normCharacters χ) := by
  let inclusion := Dynamic.Affine.centralizerHom χ
  let δ := (HaarModulus.closedRestrictCharacter (dynamicRadical ψ) (radical_isClosed ψ) (dynamicLevi χ)
      (commonDecomposition χ ψ hψ).levi_le_normalizer).comp
    (parameterHomeomorph χ).toMulEquiv.toMonoidHom
  let θ := realPowerCharacter δ ε
  have hker : commonNormKernel (normCharacters χ) ≤ θ.ker := by
    refine le_trans ?_ (ker_le_realPowerCharacter_ker δ ε)
    intro m hm
    have hZ : SubgroupFunctor.range inclusion ≤ Dynamic.centralizer ψ :=
      hψ.symm ▸ (Dynamic.Affine.isRepresentedBy_centralizerHom χ).2.le
    have hU := Dynamic.Affine.isRepresentedBy_unipotentHom ψ
    have hUc := Dynamic.Affine.isClosedSubgroup_unipotentHom ψ
    have : IsAffineHom (Dynamic.Affine.unipotentScheme ψ).X.hom := hUc.isAffineHom
    have : LocallyOfFiniteType (Dynamic.Affine.unipotentScheme ψ).X.hom := hUc.locallyOfFiniteType
    let coords := Lie.finiteCoordinates (Dynamic.Affine.unipotentScheme ψ)
    let det := (Dynamic.centralizingUnipotentAction ψ inclusion hZ hU).determinantCharacter coords
    have hn := (mem_commonNormKernel (normCharacters χ) m).mp hm det
    change fieldNormUnits F (rationalCharacterEval det m) = 1 at hn
    have habs : LocalField.residueNormalizedAbsoluteValue F (rationalCharacterEval det m : F) = 1 := by
      simpa only [fieldNormUnits_val, Units.val_one, NNReal.coe_one] using
        congrArg (fun z : ℝ≥0ˣ => ((z : ℝ≥0) : ℝ)) hn
    have hdet := RationalPointFamily.centralizingUnipotentHaarDeterminant hG ψ inclusion hZ hU
      coords (radical_isClosed ψ) m
    rw [distribHaarChar_eq_one_of_abs_eq_one F _ habs] at hdet
    exact Units.ext hdet
  letI : LocallyOfFiniteType (parameterScheme χ).X.hom := by
    rw [← (Dynamic.Affine.centralizerHom χ).hom.hom.w]
    infer_instance
  exact ⟨⟨θ, Langlands.Weil.continuous_of_open_kernel θ
    (Subgroup.isOpen_mono hker (isOpen_rationalCommonNormKernel (parameterScheme χ)))⟩, hker⟩

variable (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (hψK : ∀ g : rationalPoints G, ∃ p : dynamicParabolic ψ, ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (ψ' : Cochar) (hψ' : Dynamic.centralizer ψ' = Dynamic.centralizer χ)
  (hψ'K : ∀ g : rationalPoints G, ∃ p : dynamicParabolic ψ', ∃ k : K,
    g = (p : rationalPoints G) * (k : rationalPoints G))
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
    (commonDecomposition χ ψ' hψ') (radical_isClosed ψ'))
  (A : SmoothRep.{0, u, uV} ℂ (dynamicLevi χ))

/-- Use the genuine integral on its full convergence domain and a regular value of its
rational continuation elsewhere. The regular locus admits any presentation of the actual
operator regular at the specified parameter. -/
private def compactOperatorAt (z : unramifiedCharacters (normCharacters χ)) :
    CompactInductionPicture (commonDecomposition χ ψ hψ) K A →ₗ[ℂ]
      CompactInductionPicture (commonDecomposition χ ψ' hψ') K A := by
  classical
  exact if hz : z ∈ pairFullDomainRegion χ K hK ψ hψ ψ' A then
    DynamicCommonLeviCompact.compactFamily χ hG K hK ψ hψ hψK ψ' hψ' hψ'K hδ A ⟨z, hz⟩
  else if hp : ∃ p : ActualCommonLeviTensor.ContinuedPair χ hG K hK ψ hψ hψK ψ' hψ' hψ'K A,
      z ∈ p.regularRegion then
    hp.choose.presentation.continuedOperator ⟨z, hp.choose_spec⟩
  else 0

/-- Restrict at the input parameter, apply the operator at the specified parameter in the
same compact space, and evaluate the result at the identity. -/
private def compactOperatorIdentityEval (z z' : unramifiedCharacters (normCharacters χ)) :
    UnramifiedLeviInduction (commonDecomposition χ ψ hψ) (radical_isClosed ψ)
      (leviNormCharacters χ) (parameterTransport χ z) A →ₗ[ℂ] A :=
  (compactEvalLinear (commonDecomposition χ ψ' hψ') K A 1).comp
    ((compactOperatorAt χ ψ hψ hG K hK hψK ψ' hψ' hψ'K hδ A z').comp
      (DynamicCommonLeviCompact.compactEquiv χ hG K hK ψ hψ hψK z A).toLinearMap)

end Operators

section Coefficient

open DynamicOppositeStandardIntertwining (normCharacters radical_isClosed)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviTensor (coefficientFiber dualInductionEquiv tensorEquiv)

variable (χ : Cochar) (hG : IsConnectedReductive G)
  (K : OpenSubgroup (rationalPoints G)) (hK : IsCompact (K : Set (rationalPoints G)))
  (P P' : ParabolicPresentation χ K)
  (hδ : StandardIntertwining.SquaredModulusCompatibility
    (commonDecomposition χ P.cocharacter P.centralizer_eq) (radical_isClosed P.cocharacter)
    (commonDecomposition χ P'.cocharacter P'.centralizer_eq) (radical_isClosed P'.cocharacter))
  (A : SmoothRep.{0, u, uV} ℂ (DynamicOppositeStandardIntertwining.levi χ))

/-- Evaluate the tensor of the two opposite-pair operators. The second map uses the
functional-preserving comparison with induction at the inverse parameter. -/
private def oppositeCoefficient (z zε : unramifiedCharacters (normCharacters χ))
    (w : coefficientFiber χ P.cocharacter P.centralizer_eq A z)
    (m : DynamicOppositeStandardIntertwining.levi χ) : ℂ :=
  let first := compactOperatorIdentityEval χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A z zε
  let second := (compactOperatorIdentityEval χ P.cocharacter P.centralizer_eq hG K hK P.iwasawa
    P'.cocharacter P'.centralizer_eq P'.iwasawa hδ A.contragredient z⁻¹ z⁻¹).comp
    (dualInductionEquiv χ hG P.cocharacter P.centralizer_eq A z).toLinearEquiv.toLinearMap
  coefficientTensorMap A
    (TensorProduct.map first second ((tensorEquiv χ hG K hK P.cocharacter P.centralizer_eq
      P.iwasawa A z).symm w)) m

end Coefficient

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

variable {S : CommGroupScheme (Spec (CommRingCat.of F))} {i : S.toGrp ⟶ G}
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

private def oppositeIndex (r : CocharacterPresentation hG q) : SemistandardSpectralIndex i :=
  SemistandardSpectralIndex.ofCocharacter hG (-r.cocharacter)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
private theorem oppositeIndex_levi (r : CocharacterPresentation hG q) :
    (oppositeIndex r).levi = q.levi := by
  change Dynamic.centralizer (CommGroupScheme.groupHom (-r.cocharacter) ≫ i) = q.levi
  rw [groupHom_neg_cocharacter_comp, Dynamic.centralizer_inverseCocharacter, r.levi_eq]

private def oppositeLift (n : C.Lift t q) : C.Lift t (oppositeIndex (C.presentation q)) :=
  ⟨n.val, n.property.1, by
    apply (mk_mem_semistandardWeylConjugacySet_iff i t.1.toLevi _ (C.centralizer_le t.1) n.val).mpr
    exact (conjugateLevi_eq (C.centralizer_le t.1) (d t.1).compact n).trans
      (oppositeIndex_levi (C.presentation q)).symm⟩

open ActualCommonLeviV3 ActualConjugateLeviV3
open ActualCommonLeviCoherence (ParabolicPresentation)

section WeylFiber

variable (n : C.Lift t q) (A : Representatives a ha mu t)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "qbar" => oppositeIndex r'
set_option hygiene false in
local notation "rbar" => C.presentation qbar
set_option hygiene false in
local notation "nbar" => oppositeLift C n
set_option hygiene false in
local notation "K" => (d t.1).compact
set_option hygiene false in
local notation "g" => (compactPoint (C.centralizer_le t.1) K n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "Bg" =>
  conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "zg" => unitaryParameter χg (unitaryConjugateParameter (r).hom g 1)

/-- The opposite parabolic in the same compact as the normalized comparison. -/
private def oppositeParabolic : ParabolicPresentation χg K :=
  WeylComparison.targetParabolic r rbar (d t.1) (d qbar) (C.centralizer_le t.1)
    nbar (C.sameCompact t.1 qbar)

/-- Transport the normalized comparison value back to the actual induced fiber. -/
private def comparedOppositeValue (v : Sections t) :
    ActualCommonLeviTensor.coefficientFiber χg (rbar).hom
      (oppositeParabolic C n).centralizer_eq Bg zg :=
  (WeylComparison.targetFiberEquiv r rbar (d t.1) (d qbar) (C.centralizer_le t.1)
    nbar A.val.obj).symm (C.fiberComparison t qbar nbar A (v.val A))

private def regularizedWeakIntertwiningFiber (hi : IsMaximalSplitTorus i)
    (v : Sections t) (m : levi q) (ε : ℝ) : ℂ := by
  let P := oppositeParabolic C n
  let P' : ParabolicPresentation χg K :=
    WeylComparison.targetParabolic r r' (d t.1) (d q) (C.centralizer_le t.1)
      n (C.sameCompact t.1 q)
  let zε := zg * modulusParameter χg (rbar).hom P.centralizer_eq hG ε
  have hδ := squaredModulus_of_centralSplitTorusCharacter χg i (rbar).cocharacter
    P.centralizer_eq (r').cocharacter P'.centralizer_eq centralSplitTorusCharacter hG hi
  let mχ : DynamicOppositeStandardIntertwining.levi χg := ⟨m.val, by
    change m.val ∈ (Dynamic.centralizer χg).rationalPointSubgroup
    rw [← ((r').levi_eq.symm.trans P'.centralizer_eq)]
    exact m.property⟩
  exact (SourceConstants.gammaReal r K (d t.1).isCompact : ℂ)⁻¹ *
    oppositeCoefficient χg hG K (d t.1).isCompact P P' hδ Bg zg zε
      (comparedOppositeValue C n A v) mχ

end WeylFiber

/-- The density-free Weyl coefficient in Waldspurger VI.4.1(ii), equation (9).
After normalized comparison to the opposite parabolic, the first compact factor uses the
positive modulus twist and the smooth dual uses the unitary inverse parameter. The resulting
values at the two identities are paired at `m` using the unitary inducing representation. -/
def commonLeviRegularizedWeakIntertwiningTerm (hi : IsMaximalSplitTorus i) (n : C.Lift t q)
    (v : Sections t) (m : levi q) (ω : GlobalForm.OrbitPoint a ha mu t) (ε : ℝ) : ℂ :=
  regularizedWeakIntertwiningFiber C n
    (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) hi v m ε

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
