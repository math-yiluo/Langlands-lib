import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakJacquetBranchData
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRepresentativeLimit
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOppositeLeviCoordinates
import Langlands.GroupScheme.Rational.RootReflectionExistenceProof
import Langlands.Representation.Aubert.General.ContragredientTransport
import Langlands.Representation.Plancherel.DynamicCommonLeviContinuationReindex
import Langlands.Representation.Plancherel.DynamicCommonLeviPresentationReduction

/-! # The forward dual continuation on a weak Jacquet branch -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency.types true
set_option quotPrecheck false
set_option hygiene false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison
open DynamicCommonLeviComposition DynamicCommonLeviCompact
open DynamicOppositeCanonicalScalar (ForwardContinuation)
open Langlands.Tactic.KernelCongr
open DynamicOppositeStandardIntertwining
  (normCharacters radical_isClosed forwardFullDomainRegion conditionalSquaredModulus)
open ActualCommonLeviCoherence (ParabolicPresentation fiber)
open ActualCommonLeviCompactTensor (compactTensorEquiv)
open ActualCommonLeviV3 (UnitaryComparisonFamily unitaryParameter)
open ActualConjugateLeviCoherence (LeviNormalization)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open UnramifiedOperatorFamily
open Langlands.Induction

open private oppositeIndex oppositeParabolic compactOperatorAt
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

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

local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t) (hi : IsMaximalSplitTorus i)

local notation "r" => C.presentation t.1
local notation "r'" => C.presentation q
local notation "K" => (d t.1).compact
local notation "hK" => (d t.1).isCompact
local notation "hP" => C.centralizer_le t.1
local notation "g" => (compactPoint hP K n : rationalPoints G)
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
local notation "zg" => unitaryConjugateParameter (r).hom g 1
local notation "z" => unitaryParameter χg zg
local notation "Bg" => conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
local notation "Pbar" => oppositeParabolic C n
local notation "P'" => WeylComparison.targetParabolic r r' (d t.1) (d q) hP n (C.sameCompact t.1 q)
local notation "hδ" => squaredModulus_of_centralSplitTorusCharacter χg i
  (C.presentation (oppositeIndex r')).cocharacter (Pbar).centralizer_eq
  (r').cocharacter (P').centralizer_eq centralSplitTorusCharacter hG hi

local notation "Domain" => pairFullDomainRegion χg K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (P').cocharacter
local notation "Operator" => DynamicCommonLeviCompact.compactFamily χg hG K hK
  (Pbar).cocharacter (Pbar).centralizer_eq (Pbar).iwasawa
  (P').cocharacter (P').centralizer_eq (P').iwasawa hδ

local notation "ro" => (r').oppositePresentation
local notation "ξ" => (ro).hom
local notation "η" => Dynamic.inverseCocharacter ξ
local notation "hξ" => weakJacquetBranch_centralizer C n
local notation "B" => weakJacquetBranch C n A
local notation "dynP" => DynamicOppositeStandardIntertwining.parabolic
local notation "dynU" => DynamicOppositeStandardIntertwining.radical

private theorem oppositePresentation_inverse : η = (r').hom :=
  (congrArg Dynamic.inverseCocharacter (r').oppositePresentation_hom).trans
    (Dynamic.inverseCocharacter_inverseCocharacter (r').hom)

private theorem branchParabolic_eq : dynP (Pbar).cocharacter = dynP ξ :=
  (oppositeIndex_pointSubgroups C n).1.trans (congrArg dynP (r').oppositePresentation_hom.symm)

private theorem branchRadical_eq : dynU (Pbar).cocharacter = dynU ξ :=
  (oppositeIndex_pointSubgroups C n).2.trans (congrArg dynU (r').oppositePresentation_hom.symm)

private theorem branchOppositeParabolic_eq : dynP (P').cocharacter = dynP η :=
  congrArg dynP (oppositePresentation_inverse C (q := q)).symm

private theorem branchOppositeRadical_eq : dynU (P').cocharacter = dynU η :=
  congrArg dynU (oppositePresentation_inverse C (q := q)).symm

private theorem branchLeviChange_symm :
    (leviChange χg ξ hξ).symm = leviChange ξ χg (hξ).symm := by
  apply ContinuousMulEquiv.ext
  intro x
  apply Subtype.ext
  have h := leviChange_apply_coe χg ξ hξ ((leviChange χg ξ hξ).symm x)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  exact h.symm.trans (leviChange_apply_coe ξ χg (hξ).symm x).symm

private def dualPullbackEquiv {L M : Type u} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    [Group M] [TopologicalSpace M] [IsTopologicalGroup M] (e e' : L ≃ₜ* M) (he : e = e')
    (V : SmoothRep.{0, u, uV} ℂ M) :
    (SmoothRep.pullback e V.contragredient).representation.Equiv
      (SmoothRep.pullback e' V).contragredient.representation := by
  subst e'
  exact SmoothRep.equivOfIso (contragredientPullbackIso e V).symm

private def preservesDualEvaluation {L M : Type u} [Group L] [TopologicalSpace L]
    [IsTopologicalGroup L] [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    (e e' : L ≃ₜ* M) (V : SmoothRep.{0, u, uV} ℂ M)
    (E : (SmoothRep.pullback e V.contragredient).representation.Equiv
      (SmoothRep.pullback e' V).contragredient.representation) : Prop :=
  ∀ (l : SmoothRep.pullback e V.contragredient) (v : V), (E l).val v = l.val v

private theorem dualPullbackEquiv_preservesDualEvaluation {L M : Type u} [Group L]
    [TopologicalSpace L] [IsTopologicalGroup L] [Group M] [TopologicalSpace M]
    [IsTopologicalGroup M] (e e' : L ≃ₜ* M) (he : e = e') (V : SmoothRep.{0, u, uV} ℂ M) :
    preservesDualEvaluation e e' V (dualPullbackEquiv e e' he V) := by
  subst e'
  intro l v
  rfl

/-- Compare the smooth duals in the two coordinates on the common Levi. -/
def weakJacquetBranchDualEquiv :=
  dualPullbackEquiv (leviChange ξ χg (hξ).symm) (leviChange χg ξ hξ).symm
    (branchLeviChange_symm C n).symm Bg

/-- The change of common Levi leaves evaluation of each dual vector unchanged. -/
theorem weakJacquetBranchDualEquiv_preservesEvaluation :
    preservesDualEvaluation (leviChange ξ χg (hξ).symm) (leviChange χg ξ hξ).symm Bg
      (weakJacquetBranchDualEquiv C n A) :=
  dualPullbackEquiv_preservesDualEvaluation (leviChange ξ χg (hξ).symm) (leviChange χg ξ hξ).symm
    (branchLeviChange_symm C n).symm Bg

local notation "hη" => (Dynamic.centralizer_inverseCocharacter ξ).trans hξ
local notation "eB" => weakJacquetBranchDualEquiv C n A
local notation "eP" => branchParabolic_eq C n
local notation "eQ" => branchOppositeParabolic_eq C n
local notation "eU" => branchRadical_eq C n
local notation "eV" => branchOppositeRadical_eq C n
local notation "hRefl" => relativeRootReflectionExistence
local notation "hCST" => centralSplitTorusCharacter
local notation "sq₂" => conditionalSquaredModulus ξ hRefl hCST hG

include hi in
private theorem branchSquaredModulus :
    StandardIntertwining.SquaredModulusCompatibility (commonDecomposition χg ξ hξ)
      (radical_isClosed ξ) (commonDecomposition χg η hη) (radical_isClosed η) := by
  kexact DynamicCommonLeviPresentationReduction.squaredModulusCompatibility_ofEq
    eP rfl eU eQ eV
    (commonDecomposition χg (Pbar).cocharacter (Pbar).centralizer_eq)
    (radical_isClosed (Pbar).cocharacter)
    (commonDecomposition χg (P').cocharacter (P').centralizer_eq)
    (radical_isClosed (P').cocharacter)
    (commonDecomposition χg ξ hξ) (radical_isClosed ξ)
    (commonDecomposition χg η hη) (radical_isClosed η) hδ

local notation "sq₁" => branchSquaredModulus C n hi

private theorem iwasawa_of_same_parabolic {H : Type*} [Group H]
    {P Q : Subgroup H} (e : P = Q) (L : Set H)
    (h : ∀ g₀ : H, ∃ p : P, ∃ k : L, g₀ = (p : H) * (k : H)) :
    ∀ g₀ : H, ∃ p : Q, ∃ k : L, g₀ = (p : H) * (k : H) :=
  e ▸ h

include n in
/-- The compact factorization for the opposite presentation gives the branch factorization. -/
theorem weakBranchIwasawa (g₀ : rationalPoints G) :
    ∃ p : dynP ξ, ∃ k : K, g₀ = (p : rationalPoints G) * (k : rationalPoints G) :=
  iwasawa_of_same_parabolic eP (K : Set (rationalPoints G)) (Pbar).iwasawa g₀

include n in
/-- The target presentation gives the inverse cocharacter's compact factorization. -/
theorem weakBranchOppositeIwasawa (g₀ : rationalPoints G) :
    ∃ p : dynP η, ∃ k : K, g₀ = (p : rationalPoints G) * (k : rationalPoints G) :=
  iwasawa_of_same_parabolic eQ (K : Set (rationalPoints G)) (P').iwasawa g₀

variable
  (hPK : ∀ g₀ : rationalPoints G, ∃ p : dynP ξ, ∃ k : K,
    g₀ = (p : rationalPoints G) * (k : rationalPoints G))
  (hOppK : ∀ g₀ : rationalPoints G, ∃ p : dynP η, ∃ k : K,
    g₀ = (p : rationalPoints G) * (k : rationalPoints G))

local notation "X" => unramifiedCharacters (normCharacters ξ)
local notation "transp" => compactContinuationParameterEquiv χg ξ hξ
local notation "e₀" => compactPictureEqualPairReindex χg ξ hξ K (Bg).contragredient
  (B).contragredient eB (Pbar).cocharacter ξ (Pbar).centralizer_eq hξ eP eU
local notation "e₁" => compactPictureEqualPairReindex χg ξ hξ K (Bg).contragredient
  (B).contragredient eB (P').cocharacter η (P').centralizer_eq hη eQ eV
local notation "Forward" => ForwardContinuation ξ hRefl hCST hG K hK hPK hOppK (B).contragredient

variable
  (p : RationalOperatorContinuationData (Domain (Bg).contragredient) (Operator (Bg).contragredient))

/-- Transport a continuation for the dual standard operator to the branch data. -/
def weakBranchForward :=
  compactContinuationEqualPairReindex χg ξ hξ K hK (Bg).contragredient
    (B).contragredient eB
    (Pbar).cocharacter (P').cocharacter ξ η (Pbar).centralizer_eq (P').centralizer_eq hξ hη
    eP eQ eU eV hG (Pbar).iwasawa (P').iwasawa hPK hOppK hδ sq₁ sq₂ p

/-- The preimage of the original full domain is the branch full domain. -/
theorem weakBranchForward_fullDomain (ζ : X) :
    transp ζ ∈ Domain (Bg).contragredient ↔
      ζ ∈ forwardFullDomainRegion ξ K hK (B).contragredient := by
  kexact compactContinuationParameter_fullDomain χg ξ hξ K hK (Bg).contragredient
    (B).contragredient eB (Pbar).cocharacter (P').cocharacter ξ η
    (Pbar).centralizer_eq hξ eP eU eV ζ

/-- Regular parameters of the continued branch operator match the original ones. -/
theorem weakBranchForward_regular (ζ : X) :
    ζ ∈ (weakBranchForward C n A hi hPK hOppK p).regularRegion ↔ transp ζ ∈ p.regularRegion :=
  compactContinuationEqualPairReindex_regular χg ξ hξ K hK (Bg).contragredient
    (B).contragredient eB (Pbar).cocharacter (P').cocharacter ξ η
    (Pbar).centralizer_eq (P').centralizer_eq hξ hη eP eQ eU eV hG
    (Pbar).iwasawa (P').iwasawa hPK hOppK hδ sq₁ sq₂ p ζ

local notation "applyFormula" =>
  compactContinuationEqualPairReindex_apply χg ξ hξ K hK (Bg).contragredient
    (B).contragredient eB (Pbar).cocharacter (P').cocharacter ξ η
    (Pbar).centralizer_eq (P').centralizer_eq hξ hη eP eQ eU eV hG
    (Pbar).iwasawa (P').iwasawa hPK hOppK hδ sq₁ sq₂ p

/-- The transported continuation agrees with the original continuation on compact sections. -/
theorem weakBranchForward_apply : type_of% applyFormula := applyFormula

private theorem existsOpenPreimage {X₀ X₁ : Type*}
    [TopologicalSpace X₀] [TopologicalSpace X₁] [Mul X₀] [Mul X₁]
    (e : X₀ ≃ₜ* X₁) (Ω₀ : Set X₀) (Ω₁ U : Set X₁)
    (hopen : IsOpen U) (hne : U.Nonempty) (hsub : U ⊆ Ω₁)
    (hdom : ∀ x, e x ∈ Ω₁ ↔ x ∈ Ω₀) :
    ∃ V : Set X₀, IsOpen V ∧ V.Nonempty ∧ V ⊆ Ω₀ := by
  refine ⟨e ⁻¹' U, hopen.preimage e.continuous, ?_, fun x hx => (hdom x).mp (hsub hx)⟩
  obtain ⟨x, hx⟩ := hne
  obtain ⟨y, hy⟩ := e.surjective x
  exact ⟨y, show e y ∈ U from hy ▸ hx⟩

/-- The comparison provides a nonempty open convergence region for its forward dual integral. -/
theorem weakBranchOriginal_existsOpen :
    ∃ U : Set (unramifiedCharacters (normCharacters χg)), IsOpen U ∧ U.Nonempty ∧
      U ⊆ Domain (Bg).contragredient := by
  obtain ⟨_, _, hU, _⟩ := exists_normalizedOppositeToTarget C n A
  obtain ⟨_, _, ⟨s⟩, _, _, _, _, _, _⟩ := hU
  exact ⟨s.forwardDual.region, s.forwardDual.isOpen_region, s.forwardDual.nonempty_region,
    s.forwardDual.converges⟩

/-- The branch full convergence domain contains a nonempty open subset. -/
theorem weakBranchForward_existsOpen :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧
      U ⊆ forwardFullDomainRegion ξ K hK (B).contragredient := by
  obtain ⟨U, hU, hne, hsub⟩ := weakBranchOriginal_existsOpen C n A
  kexact existsOpenPreimage transp (forwardFullDomainRegion ξ K hK (B).contragredient)
    (Domain (Bg).contragredient) U hU hne hsub (weakBranchForward_fullDomain C n A)

/-- At any regular parameter the specified forward dual continuation realizes the selector. -/
theorem weakBranchOriginal_operatorAt (ζ : p.regularRegion) :
    compactOperatorAt χg (Pbar).cocharacter (Pbar).centralizer_eq hG K hK (Pbar).iwasawa
      (P').cocharacter (P').centralizer_eq (P').iwasawa hδ (Bg).contragredient ζ.val =
        p.continuedOperator ζ := by
  let U := (weakBranchOriginal_existsOpen C n A).choose
  have hU := (weakBranchOriginal_existsOpen C n A).choose_spec
  kexact compactOperatorAt_eq_continuedOperator χg (Pbar).cocharacter (Pbar).centralizer_eq
    hG K hK (Pbar).iwasawa (P').cocharacter (P').centralizer_eq (P').iwasawa hδ
    (Bg).contragredient p (D := U) hU.1 hU.2.1 hU.2.2 ζ

/-- The regular representative supplies the forward dual continuation at the unit parameter. -/
theorem weakBranchOriginal_existsRegular (h : RegularRepresentative C n hi A) :
    ∃ p₁ : RationalOperatorContinuationData (Domain (Bg).contragredient)
      (Operator (Bg).contragredient), (1 : unramifiedCharacters (normCharacters χg)) ∈
        p₁.regularRegion := by
  obtain ⟨_, p₁, _, _, h₁, _⟩ := h
  refine ⟨p₁, ?_⟩
  simpa only [trivialParameter_eq_one C n, inv_one] using h₁

/-- Regularity of the forward dual continuation at one is invariant under the change of Levi. -/
theorem weakBranchForward_regular_one (h : (1 : unramifiedCharacters (normCharacters χg)) ∈
    p.regularRegion) :
    (1 : X)⁻¹ ∈ (weakBranchForward C n A hi hPK hOppK p).regularRegion := by
  rw [inv_one, weakBranchForward_regular, map_one]
  exact h

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
