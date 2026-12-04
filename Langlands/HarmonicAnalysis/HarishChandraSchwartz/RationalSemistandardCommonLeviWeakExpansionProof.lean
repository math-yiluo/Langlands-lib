import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviSmoothExpansion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakPacketDecayInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeylSectionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCyclicWeakJacquetLength
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCommonLeviWeylSeparation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardOppositeLeviCoordinates
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakTensorSource
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardCompactSectionPicture
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeightedWeakBranch
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakContinuedExpansion
import Langlands.Representation.Plancherel.SpecialCompactCommonLeviSplittingProof
import Langlands.Representation.Plancherel.CoefficientTensorPullback
import Langlands.AlgebraicGeometry.AlgebraicSpace.RelativeHelpers

/-! # The common-Levi expansion of the weighted weak constant term -/

noncomputable section

set_option maxRecDepth 8192
set_option quotPrecheck false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.BruhatTits.SpecialCompact
open Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open Aubert.General.RepresentedParabolic (subgroupCongrContinuous)
open WeylComparison (dynamicInducing reverseLeviMembership)
open ActualCommonLeviV3 (unitaryParameter unitaryTwist_squareIntegrable unitaryTwist_irreducible)
open ActualCommonLeviTensor (twistObject)
open ActualCommonLeviCompactTensor (compactTensorEquiv compactFiber)
open ActualConjugateLeviCoherence (LeviNormalization)
open DynamicOppositeStandardIntertwining (parameterTransport)
open RationalDynamicSource

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualCommonLeviV3.leviLocallyCompact
  LeviNormalization.normal LeviNormalization.quotientMeasurable
  LeviNormalization.quotientBorel LeviNormalization.quotientHaar LeviNormalization.quotientInversion

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G} {hG : IsConnectedReductive G}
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
local notation "Model" p:max => chosenLeviModel p
set_option hygiene false in
local notation "Chars" p:max => unitaryUnramifiedCharacters (chosenLeviModel p).normCharacters
set_option hygiene false in
local notation "Center" p:max => (chosenLeviModel p).splitCenter (a p)
set_option hygiene false in
local notation "central" p:max => (chosenLeviModel p).splitCenter_le_center (a p) (ha p)

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {ν : cocharacterLattice S} {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

local instance sectionParabolicLocallyCompact (p : SemistandardSpectralIndex i) :
    LocallyCompactSpace (parabolic p) := (isClosed_parabolic p).locallyCompactSpace

omit [LocallyOfFiniteType G.X.hom] in
/-- The character transport of a compact lift depends only on the lifting
point, not on the compact subgroup in which it is regarded. -/
theorem conjugateCharacterEquiv_congr {p q : SemistandardSpectralIndex i}
    (hP : torusCentralizer i ≤ p.levi) {K₁ K₂ : OpenSubgroup (rationalPoints G)} (h : K₁ = K₂)
    (n₁ : CompactLift (p := p) (q := q) hP K₁) (n₂ : CompactLift (p := p) (q := q) hP K₂)
    (hn : n₁.val = n₂.val) (m : LeviModel p) (m' : LeviModel q) :
    conjugateCharacterEquiv hP K₁ n₁ m m' = conjugateCharacterEquiv hP K₂ n₂ m m' := by
  subst h
  obtain rfl : n₁ = n₂ := Subtype.ext hn
  rfl

/-- The Weyl conjugate of a representation along a compact lift depends only
on the lifting point, not on the compact subgroup in which it is regarded. -/
theorem conjugateBase_congr {p q : SemistandardSpectralIndex i}
    (hP : torusCentralizer i ≤ p.levi) {K₁ K₂ : OpenSubgroup (rationalPoints G)} (h : K₁ = K₂)
    (n₁ : CompactLift (p := p) (q := q) hP K₁) (n₂ : CompactLift (p := p) (q := q) hP K₂)
    (hn : n₁.val = n₂.val) (π : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p)) :
    conjugateBase hP K₁ n₁ π = conjugateBase hP K₂ n₂ π := by
  subst h
  obtain rfl : n₁ = n₂ := Subtype.ext hn
  rfl

/-- The scalar bookkeeping of one branch of the expansion: a weighted compact
evaluation identity, read through a coefficient map, gives the branch term. -/
theorem expansion_term_aux {V V' X : Type*} [AddCommMonoid V] [Module ℂ V] [AddCommMonoid V']
    [Module ℂ V'] [TopologicalSpace X] (f : V →ₗ[ℂ] LocallyConstant X ℂ) (y : X) (T : V' →ₗ[ℂ] V)
    {D M g χ θx : ℂ} {S P : V'} {Wv Wv' : V}
    (hEval : f (D • T S) y = M * f Wv y) (hPic : S = P) (hθ : θx = χ) (hW : Wv' = Wv) :
    D * (g⁻¹ * χ * f (T P) y) = θx * (g⁻¹ * M * f Wv' y) := by
  subst hPic hθ hW
  rw [map_smul, LocallyConstant.smul_apply, smul_eq_mul] at hEval
  linear_combination (g⁻¹ * θx) * hEval

set_option hygiene false in
local notation "πt" => orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "hsqt" => orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1)
  (ha t.1) (mu t.1) t.2
set_option hygiene false in
local notation "ωt" => discreteSeriesOrbitMap (Center t.1) (central t.1) (mu t.1)
  (chosenLeviModel t.1).normCharacters
  (discreteSeriesClass (Center t.1) (central t.1) (mu t.1) πt hsqt)
set_option hygiene false in
local notation "K₀" => (Q t).compact
set_option hygiene false in
local notation "d₀" => CompactData.atMinimalIwasawa hG hi hν (Q t).isCompact hpK₀ o
set_option hygiene false in
local notation:max "φo[" s "]" => conjugateCharacterEquiv hp (Q t).compact (n s)
  (chosenLeviModel t.1) mo
set_option hygiene false in
local notation:max "πo[" s "]" => conjugateBase hp (Q t).compact (n s) πt
set_option hygiene false in
local notation:max "Ao[" s "]" => dynamicInducing ro (πo[s]).obj
set_option hygiene false in
local notation:max "Xo[" s ", " z "]" => unitaryParameter ro.hom
  (chartUnitaryParameter mo ro (φo[s] z))
set_option hygiene false in
local notation:max "Bo[" s ", " z "]" => twistObject ro.hom (Xo[s, z]) (Ao[s])
set_option hygiene false in
local notation "Jo" => normalizedInductionFunctor
  (DynamicOppositeStandardIntertwining.decomposition ro.hom)
  (DynamicOppositeStandardIntertwining.radical_isClosed ro.hom)
set_option hygiene false in
local notation "pKo" => factorization_subtype
  (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hpK₀ ro.hom)
set_option hygiene false in
local notation "opKo" => factorization_subtype (isIwasawaPair_dynamicParabolic_of_minimal hG hi hν
  hpK₀ (Dynamic.inverseCocharacter ro.hom))
set_option hygiene false in
local notation "gammaC" => (gammaReal ro.hom (Q t).compact (Q t).isCompact : ℂ)
set_option hygiene false in
local notation "massC" => (RationalPlancherelDensity.plancherelDensityConstant i
  (C.presentation t.1).cocharacter (Q t).compact (Q t).isCompact : ℂ)
set_option hygiene false in
local notation "azo" => unitaryOrbitParameterRepresentative (chosenLeviModel t.1).normCharacters πt
  (chosenLeviModel t.1).unitaryCoordinates.toMulEquiv ((chosenLeviModel t.1).unitaryCoordinates z)
set_option hygiene false in
local notation "Indo" => (normalizedInductionFunctor (decomposition t.1) (isClosed_radical t.1)).obj
  (azo).val.obj

set_option maxHeartbeats 18000000 in
/-- The weighted common-Levi weak term is a finite smooth sum of twists of
coefficients of the actual Weyl-conjugate discrete series. -/
theorem commonLeviWeakTermExpansionStatement :
    CommonLeviWeakTermExpansionStatement C hindex Q hK hPK ρ hi := by
  intro hν _ hvertex hcompat hhaar _ τ hτ t q hEq Y
  classical
  have : Smooth G.X.hom := hG.smooth
  let o := (C.presentation q).oppositeIndex
  let ro : CocharacterPresentation hG o := (C.presentation q).oppositePresentation
  have hop : o.levi = q.levi := (C.presentation q).oppositeIndex_levi_functor_eq
  have hξ : ro.hom = Dynamic.inverseCocharacter (C.presentation q).hom :=
    (C.presentation q).oppositePresentation_hom
  let mo := (Model q).reindex hop
  have hK₀ : K₀ = K := hcompat.2.2 t
  have hpK₀ : IsIwasawaPair (standardParabolicPoints i ν ∅) (K₀).toSubgroup := hK₀.symm ▸ hPK
  have hVertex₀ : WeakExpansion.IsSpecialVertexCompact ν hi K₀ := hK₀.symm ▸ hvertex
  have hKd : K₀ = (d t.1).compact := hK₀.trans (hcompat.2.1 t.1).symm
  have hK' : (d₀).compact = (d t.1).compact := hKd
  have hW : HasWeylRepresentatives i (d t.1).compact.toSubgroup :=
    (hcompat.2.1 t.1).symm ▸ hcompat.1.2.2.1
  have hW₀ : HasWeylRepresentatives i (K₀).toSubgroup := hK₀.symm ▸ hcompat.1.2.2.1
  have hFac₀ : HasParabolicFactorization i ν (K₀).toSubgroup := hK₀.symm ▸ hcompat.1.2.2.2
  have hsource : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, A, hA, -, x, hx, hprops, hKx⟩ := hvertex
    exact ⟨hKx ▸ hprops.2.1, hi, Z, A, x, hA.omegaCompatible, hx, hKx⟩
  let hp := sourceTorusCentralizer_le_levi (C.presentation t.1)
  let ho := sourceTorusCentralizer_le_levi ro
  let Branch := SemistandardWeylConjugacyQuotient i t.1.toLevi o.toLevi hp
  have : Finite Branch := (finite_semistandardWeylQuotients i hG hi t.1.toLevi o.toLevi hp).2
  let : Fintype Branch := Fintype.ofFinite Branch
  let lift (s : Branch) := compactWeylLift (q := o) (d t.1) hp hW s
  let n (s : Branch) : CompactLift (p := t.1) (q := o) hp K₀ :=
    ⟨(lift s).val.val, by
      rw [hKd]
      exact (lift s).val.property.1, (lift s).val.property.2⟩
  let nq (s : Branch) := compactLiftReindexTarget hop hp K₀ (n s)
  let nq' (s : Branch) : CompactLift (p := t.1) (q := q) hp (d t.1).compact :=
    ⟨(nq s).val, hKd ▸ (nq s).property.1, (nq s).property.2⟩
  let πq (s : Branch) := conjugateBase hp (d t.1).compact (nq' s) πt
  have hsqo (s : Branch) : IsSquareIntegrableModCentralSubgroup (Center o) (central o)
      (πo[s]).obj.representation (mu o) :=
    compactLift_base_squareIntegrable hG a ha mu d C.presentation t (lift s).val
  have hsqq (s : Branch) : IsSquareIntegrableModCentralSubgroup (Center q) (central q)
      (πq s).obj.representation (mu q) :=
    compactLift_base_squareIntegrable hG a ha mu d C.presentation t (nq' s)
  let L := dynamicInducingLeviNormalization (C.presentation t.1) (Model t.1) (a t.1) (ha t.1)
    (mu t.1) πt hsqt
  let Lo (s : Branch) := dynamicInducingLeviNormalization ro (Model o) (a o) (ha o) (mu o)
    (πo[s]) (hsqo s)
  have hL : HasIntrinsicSourceNormalization (d t.1) πt (C.presentation t.1) L :=
    hasIntrinsicSourceNormalization_of_commonCompact hG a ha mu d C.presentation t L
      (hcompat.2.1 t.1) hsource (hhaar t.1)
      (dynamicInducingLeviNormalization_matches (C.presentation t.1) (Model t.1) (a t.1) (ha t.1)
        (mu t.1) πt hsqt)
  have hCompare (s : Branch) := (closedSectionComparison (Model t.1) mo (d t.1) d₀ hp
    (lift s).val πt (C.presentation t.1) ro hK' L hL).1
  choose comp hcomp hNatural sectionEquiv hSection hLevels using hCompare
  have hφeq (s : Branch) :
      φo[s] = conjugateCharacterEquiv hp (d t.1).compact (lift s).val (Model t.1) mo :=
    conjugateCharacterEquiv_congr hp hKd (n s) (lift s).val rfl (Model t.1) mo
  have hπeq (s : Branch) : πo[s] = conjugateBase hp (d t.1).compact (lift s).val πt :=
    conjugateBase_congr hp hKd (n s) (lift s).val rfl πt
  let θ (s : Branch) := (φo[s]).trans ((Model q).unitaryCharacterReindex hop)
  let κ (s : Branch) := (φo[s]).trans (chartUnitaryParameterEquiv mo ro)
  have hWeighted (s : Branch) := exists_weightedWeakBranchOfSection (C.presentation t.1) ro
    (Model t.1) mo πt (Q t)
    hp (n s) hi hν hpK₀ (Center t.1) (central t.1) (mu t.1) hsqt (Lo s)
    (SourceConstants.isCommonLeviSplitting_of_conjugate_centralizer
      StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong
      hG hi hν K₀ hW₀ hFac₀ (n s).val (C.presentation t.1).cocharacter ro.cocharacter
      (ro.levi_eq.trans (conjugateAnchor_eq hp K₀ (n s) (C.presentation t.1).hom
        (C.presentation t.1).levi_eq).symm))
    (fun x hx => specialVertexCompact_parabolic_split hG hi hν hVertex₀ ro.cocharacter x hx)
    (fun x hx => specialVertexCompact_oppositeParabolic_split hG hi hν hVertex₀ ro.cocharacter x hx)
    (sectionEquiv s Y)
  choose P V hVo hVd W hWmem hWeight using hWeighted
  obtain ⟨Us, hUso, hUsd, hUs⟩ :=
    exists_denseOpen_chartInduction (Model t.1) (C.presentation t.1) πt L
  choose Ut hUto hUtd hUt using fun s : Branch =>
    exists_denseOpen_chartInduction mo ro (πo[s]) (Lo s)
  let U := Us ∩ ⋂ s : Branch, (φo[s]) ⁻¹' Ut s ∩ (κ s) ⁻¹' V s
  have hOpen (s : Branch) : IsOpen ((φo[s]) ⁻¹' Ut s ∩ (κ s) ⁻¹' V s) :=
    ((hUto s).preimage (φo[s]).continuous).inter ((hVo s).preimage (κ s).continuous)
  have hDense (s : Branch) : Dense ((φo[s]) ⁻¹' Ut s ∩ (κ s) ⁻¹' V s) :=
    ((φo[s]).toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr (hUtd s)).inter_of_isOpen_right
      ((κ s).toHomeomorph.isOpenQuotientMap.dense_preimage_iff.mpr (hVd s))
      ((hVo s).preimage (κ s).continuous)
  have hU : Dense U := hUsd.inter_of_isOpen_left
    (Langlands.AlgebraicGeometry.AlgebraicSpace.dense_iInter_of_isOpen_finite hOpen hDense) hUso
  let e := subgroupCongrContinuous (congrArg SubgroupFunctor.rationalPointSubgroup hop)
  let eD := ro.literalLeviHomeomorph.trans e
  have heD (y : DynamicOppositeStandardIntertwining.levi ro.hom) :
      (eD y : rationalPoints G) = y.val := ro.literalLeviHomeomorph_coe y
  have heD' (x : levi q) : (eD.symm x : rationalPoints G) = x.val := by
    simpa only [eD.apply_symm_apply] using (heD (eD.symm x)).symm
  let transfer (s : Branch) : CoefficientTensor (Ao[s]) ≃ₗ[ℂ] CoefficientTensor (πq s).obj :=
    (coefficientTensorPullbackEquiv eD.symm (Ao[s])).trans (coefficientTensorCongr
      (Representation.Equiv.mk (LinearEquiv.refl ℂ (πt).obj) fun x => by
        apply LinearMap.ext
        intro v
        change (πt).obj.representation (leviPullback hp K₀ (n s)
          ((conjugationEquiv 1 (reverseLeviMembership ro)) (eD.symm x))) v =
          (πt).obj.representation (leviPullback hp (d t.1).compact (nq' s) x) v
        refine congrArg (fun y => (πt).obj.representation y v) ?_
        apply Subtype.ext
        simp only [nq', nq, compactLiftReindexTarget, leviPullback, conjugationEquiv_apply,
          inv_one, one_mul, mul_one, heD']))
  have hTransfer (s : Branch) (w : CoefficientTensor (Ao[s])) (x : levi q) :
      coefficientTensorMap (πq s).obj (transfer s w) x =
        coefficientTensorMap (Ao[s]) w (eD.symm x) := by
    dsimp only [transfer, LinearEquiv.trans_apply]
    rw [coefficientTensorMap_congr, coefficientTensorMap_coefficientTensorPullbackEquiv]
  let F (s : Branch) (z : Fin (rationalImageRank (Model q).scheme) → Circle) :=
    transfer s ((gammaC⁻¹ * massC) • W s z)
  have hF (s : Branch) : F s ∈ finiteSmoothFamilies _ _ :=
    mem_finiteSmoothFamilies_linearMap
      ((finiteSmoothFamilies _ _).smul_mem (gammaC⁻¹ * massC) (hWmem s)) (transfer s).toLinearMap
  apply commonLeviSmoothExpansion_of_dense C Q hi τ hτ t q Y πq hsqq
    (fun s => ((θ s : Chars t.1 →ₜ* Chars q))) (fun s => (θ s).surjective) F hF hU
  intro z hz x
  simp only [ContinuousMonoidHom.coe_coe]
  change z ∈ Us ∧ z ∈ ⋂ s : Branch, (φo[s]) ⁻¹' Ut s ∩ (κ s) ⁻¹' V s at hz
  have hAd : (Indo).IsAdmissible := by
    let := Induction.compactSpace_leftQuotient_of_compact_representatives (parabolic t.1)
      (d t.1).isCompact (d t.1).factorization_mem
    exact normalizedInductionFunctor_obj_isAdmissible (decomposition t.1) (isClosed_radical t.1)
      (d t.1).projection_continuous (azo).val.obj (azo).val.property.2
  obtain ⟨w, hw⟩ : ∃ w : CoefficientTensor (Indo),
      coefficientTensorMap (Indo) w = C.componentCoefficient t Y (ωt z) := by
    obtain ⟨w, hw⟩ := exists_coefficientTensor_eq_componentCoefficient_twist C t
      ((Model t.1).unitaryCoordinates.symm ((Model t.1).unitaryCoordinates z)) Y
    refine ⟨w, hw.trans ?_⟩
    exact congrArg (fun y => C.componentCoefficient t Y (ωt y))
      ((Model t.1).unitaryCoordinates.symm_apply_apply z)
  have hZ (s : Branch) : φo[s] z ∈ Ut s ∧ κ s z ∈ V s := Set.mem_iInter.mp hz.2 s
  have hIr (s : Branch) := (hUt s _ (hZ s).1).2
  have hES (s : Branch) :
      Nonempty ((Indo).representation.Equiv ((Jo).obj (Bo[s, z])).representation) := by
    have hIrD := hIr s
    rw [hφeq s, hπeq s] at hIrD
    have h := nonempty_equiv_normalizedInduction_chart_conjugate (Model t.1) (C.presentation t.1)
      πt mo ro (d t.1) hp (lift s).val d₀ hK' L (comp s) (hcomp s) z (hUs z hz.1).2 hIrD
    rw [← hφeq s, ← hπeq s] at h
    exact h
  let E (s : Branch) := Classical.choice (hES s)
  have hBsq (s : Branch) : IsSquareIntegrableModCentralSubgroup (Lo s).center (Lo s).central
      (Bo[s, z]).representation (Lo s).quotientMeasure :=
    unitaryTwist_squareIntegrable ro.hom (Ao[s]) (Lo s).center (Lo s).central
      (Lo s).quotientMeasure (Lo s).squareIntegrable (chartUnitaryParameter mo ro (φo[s] z))
  have hB (s : Branch) : (Bo[s, z]).IsAdmissible := (hBsq s).1
  have hBir (s : Branch) : (Bo[s, z]).IsIrreducible := unitaryTwist_irreducible ro.hom (Ao[s])
    (Lo s).irreducible (chartUnitaryParameter mo ro (φo[s] z))
  have hne (s s' : Branch) (hne : s ≠ s') :
      IsEmpty ((Bo[s, z]).representation.Equiv (Bo[s', z]).representation) := by
    have hne' : liftClass (d t.1) hp (lift s).val ≠ liftClass (d t.1) hp (lift s').val := by
      simpa only [(lift s).property, (lift s').property] using hne
    have h := commonLevi_conjugates_inequivalent hp ho (hop.trans hEq) (d t.1) (azo).val.obj
      (hUs z hz.1).1 (lift s).val (lift s').val hne'
    refine ⟨fun f => h.false ?_⟩
    rw [hφeq s, hπeq s, hφeq s', hπeq s'] at f
    let es := chartTwistEquiv_conjugate (Model t.1) πt mo ro (d t.1) hp (lift s).val z
    let es' := chartTwistEquiv_conjugate (Model t.1) πt mo ro (d t.1) hp (lift s').val z
    let ef := es.trans (f.trans es'.symm)
    exact Representation.Equiv.mk ef.toLinearEquiv fun l => by
      have he := ef.isIntertwining' (ro.literalLeviHomeomorph.symm l)
      change _ * (azo).val.obj.representation (leviPullback hp (d t.1).compact (lift s).val
          (ro.literalLeviHomeomorph (ro.literalLeviHomeomorph.symm l))) =
        (azo).val.obj.representation (leviPullback hp (d t.1).compact (lift s').val
          (ro.literalLeviHomeomorph (ro.literalLeviHomeomorph.symm l))) * _ at he
      rwa [ContinuousMulEquiv.apply_symm_apply] at he
  have hScalar (s : Branch) := exists_unitaryScalarRestriction_of_squareIntegrable
    (Bo[s, z]).representation (Lo s).center (Lo s).central (Lo s).quotientMeasure (hBsq s)
    (dynamicContractingHom ro.hom τ) (dynamicContractingHom_mem_center ro.hom τ)
  choose ψ hψ hψact using hScalar
  have hLen := repLength_dynamicCyclicWeakJacquet_le_card_commonLevi ro (a := a o) (ha o)
    (C.presentation t.1) hi (hop.trans hEq) hp ho (a t.1) (ha t.1) (mu t.1) (azo).val
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t (azo)) τ hτ
  rw [Nat.card_eq_fintype_card] at hLen
  have hWAt (s : Branch) := hWeight s z (by
    change chartUnitaryParameter mo ro (φo[s] z) ∈ V s
    simpa only [κ, ContinuousMulEquiv.trans_apply, chartUnitaryParameterEquiv_apply] using (hZ s).2)
  choose hReg heval using hWAt
  have hReg' (s : Branch) : (Xo[s, z])⁻¹ ∈ (P s).forward.regularRegion := hReg s
  have hWeak : oppositeWeakConstantTerm (C.presentation q) τ
      (C.componentCoefficient t Y (ωt z)) x =
      dynamicWeakCoefficientTensor ro.hom τ hτ (Indo) hAd w (eD.symm x) := by
    rw [← hw]
    exact oppositeWeakConstantTerm_eq_dynamicWeakCoefficientTensor_of_cocharacter_eq
      (C.presentation q) ro.hom hξ τ hτ (Indo) hAd w x (eD.symm x) (heD' x)
  have hSum := dynamicWeakCoefficientTensor_eq_sum_of_continuedBranches ro.hom hG τ hτ
    (Indo) hAd K₀ (Q t).isCompact pKo opKo (Q t).reflection (Q t).centralCharacters
    (fun s => Ao[s]) (fun s => Xo[s, z]) P hReg' E hB hBir hne ψ hψ hψact hLen w (eD.symm x)
  rw [hWeak, hSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hCoord : (conjugateUnitaryCoordinates (Model t.1) mo hp (d t.1).compact
      (lift s).val).symm (mo.unitaryCoordinates (φo[s] z)) = (Model t.1).unitaryCoordinates z := by
    apply (conjugateUnitaryCoordinates (Model t.1) mo hp (d t.1).compact (lift s).val).injective
    rw [ContinuousMulEquiv.apply_symm_apply]
    change mo.unitaryCoordinates (φo[s] z) = mo.unitaryCoordinates
      (conjugateCharacterEquiv hp (d t.1).compact (lift s).val (Model t.1) mo
        ((Model t.1).unitaryCoordinates.symm ((Model t.1).unitaryCoordinates z)))
    rw [ContinuousMulEquiv.symm_apply_apply, hφeq s]
  have hReal := coefficientMap_realizingFamily_parameter (Model t.1) (d t.1)
    (C.presentation t.1) πt Y L mo d₀ ro hp (lift s).val hK' (comp s) (hcomp s) (sectionEquiv s)
    (hSection s) (mo.unitaryCoordinates (φo[s] z))
  rw [hCoord] at hReal
  have h3 := hReal.trans (componentCoefficient_eq_parameter_coefficient C t z Y).symm
  have h4 := h3.trans hw.symm
  have hPic := dynamicCompactSection_eq_compactCellCoefficientPicture_of_eq mo d₀ ro
    (πo[s]) (sectionEquiv s Y) (Lo s) (φo[s] z) pKo (hB s) (Indo) (E s) (hIr s) w
    (conjugateBase hp (d t.1).compact (lift s).val πt) (hπeq s).symm (sectionEquiv s Y) HEq.rfl h4
  have hφ : ((θ s z).val x : ℂ) = ((parameterTransport ro.hom (Xo[s, z])).val (eD.symm x) : ℂ) := by
    have h := (Model q).unitaryCharacterReindex_eval hop (φo[s] z) (ro.literalLeviHomeomorph (eD.symm x))
    change (θ s z).val (eD (eD.symm x)) = _ at h
    rw [ContinuousMulEquiv.apply_symm_apply] at h
    rw [chartUnitaryParameter_eq_characterRestrict, ro.parameterTransport_characterRestrict_apply]
    exact congrArg (fun c : ℂˣ => (c : ℂ)) h
  have hCoord' : (Model q).unitaryCoordinates (θ s z) = mo.unitaryCoordinates (φo[s] z) :=
    (Model q).unitaryCoordinates_unitaryCharacterReindex hop (φo[s] z)
  have hEval := congrArg (fun c : CoefficientTensor (Ao[s]) =>
    coefficientTensorMap (Ao[s]) c (eD.symm x)) (heval s)
  simp only [map_smul, LocallyConstant.smul_apply, smul_eq_mul] at hEval
  have hJ : (⟨_, hReg s⟩ : ↥((P s).forward.regularRegion)) = ⟨(Xo[s, z])⁻¹, hReg' s⟩ := rfl
  rw [hJ] at hEval
  simp only [F, hTransfer, map_smul, LocallyConstant.smul_apply, smul_eq_mul]
  exact expansion_term_aux (coefficientTensorMap (Ao[s])) (eD.symm x) _ hEval hPic hφ
    (congrArg (W s) hCoord')

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
