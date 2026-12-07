import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakNormalizerConull
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchContinuation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDynamicWeakForwardExpansion
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakTensorSource
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceConstantIndependenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketOppositeThresholdProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningInputs
import Langlands.Representation.Plancherel.CoefficientTensorPullback
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalLeviDynamicIwasawa
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceCoefficientTransportProof
import Langlands.Representation.Plancherel.CommonLeviCompactEvaluation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWeakBranchCoefficient

/-! # The pointwise weak intertwining expansion -/

noncomputable section

set_option maxRecDepth 8192
set_option quotPrecheck false
set_option hygiene false

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal TensorProduct
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel
open Langlands.BruhatTits.SpecialCompact Langlands.AlgebraicGeometry.PointTopology
open Langlands.Jacquet

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison
open ActualCommonLeviTensor (twistObject)
open ActualCommonLeviCoherence (ParabolicPresentation)
open ActualCommonLeviV3 (unitaryParameter)
open ActualConjugateLeviV3 (unitaryConjugateParameter)
open DynamicOppositeStandardIntertwining
  (normCharacters parameterTransport forwardFullDomainRegion)
open DynamicOppositeCanonicalScalar (ForwardContinuation)
open UnramifiedOperatorFamily RationalDynamicSource
open Langlands.Tactic.KernelCongr
open WeakExpansion

open private oppositeIndex oppositeLift oppositeParabolic comparedOppositeValue
  from Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakIntertwiningTerm

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicCommonLeviContinuation.radicalMeasurable DynamicCommonLeviContinuation.radicalBorel
  DynamicCommonLeviContinuation.intersectionMeasurable
  DynamicCommonLeviContinuation.intersectionBorel
  DynamicCommonLeviContinuation.quotientMeasurable DynamicCommonLeviContinuation.quotientBorel
  ActualCommonLeviV3.parabolicLocallyCompact ActualCommonLeviV3.radicalLocallyCompact
  ActualCommonLeviV3.leviLocallyCompact
  ActualConjugateLeviCoherence.LeviNormalization.normal
  ActualConjugateLeviCoherence.LeviNormalization.quotientMeasurable
  ActualConjugateLeviCoherence.LeviNormalization.quotientBorel
  ActualConjugateLeviCoherence.LeviNormalization.quotientHaar
  ActualConjugateLeviCoherence.LeviNormalization.quotientInversion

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

local notation "Theta" => RationalSemistandardTheta.{u, uV} a ha mu
local notation "Sections" => rationalSemistandardThetaComponentSpace.{u, uV} a ha mu d

variable {t : Theta} {q : SemistandardSpectralIndex i} (A : Representatives a ha mu t)

local notation "π" => (normalizedInductionFunctor (decomposition t.1)
  (isClosed_radical t.1)).obj A.val.obj
local notation "K₀" => (d t.1).compact
local notation "hK₀" => (d t.1).isCompact
local notation "rq" => C.presentation q
local notation "ro" => (rq).oppositePresentation
local notation "ξ" => (ro).hom
local notation "χspace" => unramifiedCharacters (normCharacters ξ)
local notation "dynP" => DynamicOppositeStandardIntertwining.parabolic
local notation "dynM" => DynamicOppositeStandardIntertwining.levi
local notation "dynPbar" => DynamicOppositeStandardIntertwining.oppositeParabolic
local notation "dynD" => DynamicOppositeStandardIntertwining.decomposition
local notation "dynDbar" => DynamicOppositeStandardIntertwining.oppositeDecomposition
local notation "dynUclosed" => DynamicOppositeStandardIntertwining.radical_isClosed
local notation "J" => normalizedInductionFunctor (dynD ξ) (dynUclosed ξ)
local notation "hRefl" => relativeRootReflectionExistence
local notation "hCST" => centralSplitTorusCharacter

set_option maxHeartbeats 1500000 in
private theorem sourceCoefficientTensor (v : Sections t) :
    ∃ w : CoefficientTensor (π), coefficientTensorMap (π) w =
      C.componentCoefficient t v (GlobalSynthesis.componentOrbitPoint a ha mu t A) := by
  have h := componentCoefficient_mem_coefficientFunctionSpace C t v A
  rw [coefficientFunctionSpace_eq_map] at h
  obtain ⟨_, ⟨w, rfl⟩, hw⟩ := h
  exact ⟨w, LocallyConstant.ext (congrFun hw)⟩

private def twistOneEquiv (B : SmoothRep.{0, u, uV} ℂ (dynM ξ)) :
    (twistObject ξ (1 : χspace) B).representation.Equiv B.representation :=
  twistEquivOfEqOne B (parameterTransport ξ (1 : χspace)).val.toMonoidHom _
    (by rw [map_one]; rfl)

variable (hP : ∀ x : rationalPoints G, ∃ p : dynP ξ, ∃ k : K₀,
    x = (p : rationalPoints G) * (k : rationalPoints G))
  (hPbar : ∀ x : rationalPoints G, ∃ p : dynPbar ξ, ∃ k : K₀,
    x = (p : rationalPoints G) * (k : rationalPoints G))

local notation "Fwd" B:max =>
  ForwardContinuation ξ hRefl hCST hG K₀ hK₀ hP hPbar (B).contragredient
local notation "Tw" B:max => twistObject ξ (1 : χspace) B

private def branchCoefficient (B : SmoothRep.{0, u, uV} ℂ (dynM ξ))
    (p : Fwd B) (hp : (1 : χspace)⁻¹ ∈ p.regularRegion)
    (hB : (Tw B).IsAdmissible) (E : (π).representation.Equiv ((J).obj (Tw B)).representation)
    (w : CoefficientTensor (π)) (m : dynM ξ) : ℂ :=
  coefficientTensorMap B
    (TensorProduct.map (compactPictureEvalOne (dynD ξ) K₀ B)
      ((compactPictureEvalOne (dynDbar ξ) K₀ B.contragredient).comp
        (p.continuedOperator ⟨(1 : χspace)⁻¹, hp⟩))
      (compactCellCoefficientPicture ξ hG K₀ hK₀ hP B 1 hB (π) E w)) m

variable [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  (hi : IsMaximalSplitTorus i) (hEq : q.levi = t.1.levi)

local notation "W" => SemistandardWeylConjugacyQuotient i t.1.toLevi q.toLevi
  (C.centralizer_le t.1)

variable [Finite (relativeWeylGroup i)] (lift : W → C.Lift t q)
  (hlift : ∀ s, liftClass (d t.1) (C.centralizer_le t.1) (lift s) = s)

local notation "B" s:max => weakJacquetBranch C (lift s) A
local notation "L" s:max => weakJacquetBranch_normalization C (lift s) A

include hi hEq hlift in
set_option maxHeartbeats 6500000 in
private theorem regularRepresentative_weakCoefficient
    (hA : IsNormalizerRegular A.val.obj)
    (p : ∀ s, Fwd (B s))
    (hp : ∀ s, (1 : χspace)⁻¹ ∈ (p s).regularRegion)
    (τ : Fˣ) (hτ : Tendsto (fun n : ℕ => (τ : F) ^ n) atTop (𝓝 0)) :
    letI := hG.smooth
    ∃ (hB : ∀ s, (Tw (B s)).IsAdmissible)
      (E : ∀ s, (π).representation.Equiv ((J).obj (Tw (B s))).representation),
      ∀ (w : CoefficientTensor (π)) (m : dynM ξ),
        dynamicWeakCoefficientTensor ξ τ hτ (π) (weakExpansion_sourceAdmissible (d := d) A) w m =
          semistandardWeylConjugacySum i t.1.toLevi q.toLevi (C.centralizer_le t.1)
            (fun s => (gammaReal ξ K₀ hK₀ : ℂ)⁻¹ *
              branchCoefficient C A hP hPbar (B s) (p s) (hp s) (hB s) (E s) w m) := by
  classical
  let := hG.smooth
  let : Fintype W := Fintype.ofFinite W
  let e (s : W) := twistOneEquiv C (B s)
  let E (s : W) :=
    (weakJacquetBranch_nonempty_equiv C (lift s) A hA).some.trans
      (normalizedInductionEquivOfEquiv (dynD ξ) (dynUclosed ξ) (e s).symm)
  have hsq (s : W) := isSquareIntegrableModCentralSubgroup_of_equiv
    (L s).center (L s).central (e s).symm (L s).quotientMeasure (L s).squareIntegrable
  have hB (s : W) : (Tw (B s)).IsAdmissible := (hsq s).1
  have hBir (s : W) : (Tw (B s)).IsIrreducible :=
    (isIrreducible_iff_of_equiv (e s)).mpr (L s).irreducible
  have hne (s s' : W) (hne : s ≠ s') :
      IsEmpty ((Tw (B s)).representation.Equiv (Tw (B s')).representation) :=
    ⟨fun f => (weakJacquetBranch_inequivalent C (lift s) A hEq hA (lift s')
      (by simpa only [hlift] using hne)).false ((e s).symm.trans (f.trans (e s')))⟩
  have hScalar (s : W) := exists_unitaryScalarRestriction_of_squareIntegrable
    (Tw (B s)).representation (L s).center (L s).central (L s).quotientMeasure (hsq s)
    (dynamicContractingHom ξ τ) (dynamicContractingHom_mem_center ξ τ)
  choose ψ hψ hψact using hScalar
  have hLen := weakExpansion_sourceLength C A hi hEq τ hτ
  rw [Nat.card_eq_fintype_card] at hLen
  have hOpen (s : W) := weakBranchForward_existsOpen C (lift s) A
  choose U hU hUne hUsub using hOpen
  refine ⟨hB, E, fun w m => ?_⟩
  have hsum := dynamicWeakCoefficientTensor_eq_sum_of_forwardContinuations
    ξ hG τ hτ (π) (weakExpansion_sourceAdmissible (d := d) A)
    K₀ hK₀ hP hPbar hRefl hCST (fun s => B s) (fun _ => 1) p U
    hU hUne hUsub hp E hB hBir hne ψ hψ hψact hLen w m
  refine hsum.trans (Finset.sum_congr rfl fun s _ => ?_)
  rw [show (parameterTransport ξ (1 : χspace)).val m = 1 by rw [map_one]; rfl,
    Units.val_one, mul_one]
  rfl

section Assembly

section ComparedFiber

variable (n : C.Lift t q)

local notation "r" => C.presentation t.1
local notation "qbar" => oppositeIndex rq
local notation "rbar" => C.presentation qbar
local notation "g" => (compactPoint (C.centralizer_le t.1) K₀ n : rationalPoints G)
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
local notation "zg" => unitaryConjugateParameter (r).hom g 1
local notation "Bg" => conjugateRepresentation (r).hom g
  (WeylComparison.dynamicInducing r A.val.obj)
local notation "Pbar" => oppositeParabolic C n
local notation "Dg" => conjugateNormalization
  (representativeNormalization (chosenLeviModel t.1) r (base a ha mu t) (C.normalization t) A) g
local notation "nbar" => oppositeLift C n
local notation "Abar" => C.representative t qbar nbar A
local notation "e" => WeylComparison.targetFiberEquiv r rbar (d t.1) (d qbar)
  (C.centralizer_le t.1) nbar A.val.obj
local notation "hδ" => rationalSemistandardModularNormalization hG hi

omit [Finite (relativeWeylGroup i)] in
include hi in
set_option maxHeartbeats 1300000 in
private theorem actualOppositeFiber_coefficient
    (u : ActualCommonLeviTensor.coefficientFiber χg (rbar).hom (Pbar).centralizer_eq
      Bg (unitaryParameter χg zg)) :
    rationalSemistandardFourierFiberCoefficient hG a ha mu d hδ
      (C.target t qbar nbar) Abar (e u) =
    ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg K₀ hK₀ Pbar zg u := by
  have hAdm := isAdmissible_comp_continuousMulEquiv A.val.obj.representation
    (conjugationEquiv g (WeylOrbits.conjugationMembership (C.centralizer_le t.1) K₀ nbar))
    (rationalSemistandardFourierRepresentative_isSquareIntegrable a ha mu t A).1
  have h := WeylComparison.coefficientMap_targetFiberEquiv r rbar (d t.1) (d qbar)
    (C.centralizer_le t.1) nbar (C.sameCompact t.1 qbar) A.val.obj (hδ qbar)
    (by
      dsimp only [SmoothRep.IsAdmissible, conjugationFunctor, SmoothRep.pullbackFunctor,
        WeylOrbits.compactPoint] at ⊢
      dsimp only [WeylOrbits.compactPoint] at hAdm
      exact hAdm)
    Dg u
  dsimp only [rationalSemistandardFourierFiberCoefficient, rationalSemistandardFourierCoefficientMap,
    WeylSectionComparisonData.target, InvariantComparison.targetIndex, Association.conjugateFullIndex,
    WeylSectionComparisonData.representative, InvariantComparison.targetRepresentative,
    unitaryOrbitRepresentativeBaseEquiv, Equiv.symm, Equiv.coe_fn_mk,
    WeylOrbits.conjugateRepresentative, WeylOrbits.pullbackRepresentative,
    IrreducibleAdmissibleRep.pullback, WeylOrbits.leviPullback, WeylOrbits.compactPoint,
    oppositeParabolic, oppositeLift]
  dsimp only [WeylOrbits.compactPoint, conjugationFunctor, SmoothRep.pullbackFunctor,
    oppositeLift] at h
  with_reducible_and_instances exact h

omit [Finite (relativeWeylGroup i)] in
include hi in
set_option maxHeartbeats 1300000 in
private theorem comparedOppositeValue_coefficient (v : Sections t) :
    ActualConjugateLeviCoherence.coefficientMap χg hG Bg Dg K₀ hK₀ Pbar zg
      (comparedOppositeValue C n A v) =
    C.componentCoefficient t v (GlobalSynthesis.componentOrbitPoint a ha mu t A) := by
  have he : e (comparedOppositeValue C n A v) = C.fiberComparison t qbar nbar A (v.val A) := by
    dsimp only [comparedOppositeValue]
    apply Representation.Equiv.apply_symm_apply
  have hh := congrArg (rationalSemistandardFourierFiberCoefficient hG a ha mu d hδ
    (C.target t qbar nbar) Abar) he
  exact (actualOppositeFiber_coefficient C A hi n (comparedOppositeValue C n A v)).symm.trans
    (hh.trans ((fiberCoefficient_fiberComparison hδ C t qbar nbar A (v.val A)).trans
      (componentCoefficient_componentOrbitPoint hδ C t v A).symm))

end ComparedFiber

private def weakLeviPoint (m : levi q) : dynM ξ :=
  ⟨m.val, by
    change m.val ∈ (Dynamic.centralizer ξ).rationalPointSubgroup
    rw [(ro).levi_eq, (rq).oppositeIndex_levi_functor_eq]
    exact m.property⟩

private def regularBranchForward (n : C.Lift t q) (h : RegularRepresentative C n hi A) :
    Fwd (weakJacquetBranch C n A) :=
  branchForward C n A hi hP hPbar (weakBranchOriginal_existsRegular C n A hi h).choose

omit [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [Finite (relativeWeylGroup i)] in
set_option maxHeartbeats 400000 in
private theorem regularBranchForward_regular (n : C.Lift t q)
    (h : RegularRepresentative C n hi A) :
    (1 : χspace)⁻¹ ∈ (regularBranchForward C A hP hPbar hi n h).regularRegion :=
  branchForward_regular_one C n A hi hP hPbar (weakBranchOriginal_existsRegular C n A hi h).choose
    (weakBranchOriginal_existsRegular C n A hi h).choose_spec

variable [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))

private def BranchSummandComparison : Prop :=
  ∀ (t : Theta) (q : SemistandardSpectralIndex i) (n : C.Lift t q)
    (A : Representatives a ha mu t) (_ : IsNormalizerRegular A.val.obj)
    (h : RegularRepresentative C n hi A)
    (hP : ∀ x : rationalPoints G, ∃ p : dynP ξ, ∃ k : K₀,
      x = (p : rationalPoints G) * (k : rationalPoints G))
    (hPbar : ∀ x : rationalPoints G, ∃ p : dynPbar ξ, ∃ k : K₀,
      x = (p : rationalPoints G) * (k : rationalPoints G)),
    letI := hG.smooth
    ∀ (hB : (Tw (weakJacquetBranch C n A)).IsAdmissible)
      (E : (π).representation.Equiv ((J).obj (Tw (weakJacquetBranch C n A))).representation)
      (v : Sections t) (w : CoefficientTensor (π)),
      coefficientTensorMap (π) w =
        C.componentCoefficient t v (GlobalSynthesis.componentOrbitPoint a ha mu t A) →
      ∀ (m : levi q) (x : rationalPoints G),
        (SourceConstants.gammaReal (C.presentation t.1) K₀ hK₀ : ℂ)⁻¹ *
          branchCoefficient C A hP hPbar (weakJacquetBranch C n A)
            (regularBranchForward C A hP hPbar hi n h)
            (regularBranchForward_regular C A hP hPbar hi n h) hB E
            (coefficientTensorAction (π) (x, 1) w) (weakLeviPoint C m) =
          weakIntertwiningSummandFiber C n A hi v m x

omit [Finite (relativeWeylGroup i)] in
set_option maxHeartbeats 10000000 in
private theorem weakExpansion_of_branchComparison (hbranch : BranchSummandComparison C hi) :
    CommonLeviWeakTermIntertwiningExpansionStatement C hindex Q hK hPK ρ hi := by
  intro hν _ _ hcompat _ _ τ hτ t q hEq _
  classical
  let := hG.smooth
  let _ := hG.finite_relativeWeylGroup i hi
  intro W' lift hlift v m
  have hK0 : K₀ = K := hcompat.2.1 t.1
  have hmin : IsIwasawaPair (standardParabolicPoints i ν ∅) (K₀).toSubgroup := hK0.symm ▸ hPK
  have hP (x : rationalPoints G) : ∃ p : dynP ξ, ∃ k : K₀,
      x = (p : rationalPoints G) * (k : rationalPoints G) := by
    obtain ⟨p, hp, k, hk, hpk⟩ := isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hmin ξ x
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, hpk⟩
  have hPbar (x : rationalPoints G) : ∃ p : dynPbar ξ, ∃ k : K₀,
      x = (p : rationalPoints G) * (k : rationalPoints G) := by
    obtain ⟨p, hp, k, hk, hpk⟩ := isIwasawaPair_dynamicParabolic_of_minimal hG hi hν hmin
      (Dynamic.inverseCocharacter ξ) x
    exact ⟨⟨p, hp⟩, ⟨k, hk⟩, hpk⟩
  have hgamma : gammaReal ξ K₀ hK₀ = SourceConstants.gammaReal (C.presentation t.1) K₀ hK₀ :=
    congrArg ENNReal.toReal (sourceConstantParabolicIndependence (i := i) hG hi ν hν K₀ hK₀
      (hK0.symm ▸ hcompat.1) (rq).oppositeIndex t.1 ro (C.presentation t.1)
      ((rq).oppositeIndex_levi_functor_eq.trans hEq)).1
  have hreg : ∀ᵐ ω ∂GlobalSynthesis.componentOrbitMeasure a ha mu hindex t,
      ∀ s : W, RegularRepresentative C (lift s) hi
        (Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)) :=
    ae_all_iff.mpr fun s => ae_regularRepresentative C (lift s) hi hindex
  filter_upwards [ae_normalizerRegularRepresentative hindex t (C.presentation t.1), hreg]
    with ω hnorm hr
  let A := Classical.choose (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)
  have hω : GlobalSynthesis.componentOrbitPoint a ha mu t A = ω :=
    Classical.choose_spec (GlobalSynthesis.componentOrbitPoint_surjective a ha mu t ω)
  have hA := hnorm A hω
  obtain ⟨w, hw⟩ := sourceCoefficientTensor C A v
  let p (s : W) := regularBranchForward C A hP hPbar hi (lift s) (hr s)
  have hp (s : W) := regularBranchForward_regular C A hP hPbar hi (lift s) (hr s)
  obtain ⟨hB, E, hsum⟩ :=
    regularRepresentative_weakCoefficient C A hP hPbar hi hEq lift hlift hA p hp τ hτ
  intro u
  let w' := coefficientTensorAction (π) ((u : rationalPoints G), 1) w
  have hleft : commonLeviWeakTerm C τ t q v m ω u =
      dynamicWeakCoefficientTensor ξ τ hτ (π) (weakExpansion_sourceAdmissible (d := d) A)
        w' (weakLeviPoint C m) := by
    have hcoef (g : rationalPoints G) : coefficientTensorMap (π) w' g =
        C.componentCoefficient t v ω (g * (u : rationalPoints G)) := by
      rw [coefficientTensorMap_action]
      simp only [inv_one, one_mul, hw, hω]
    unfold commonLeviWeakTerm
    simp only [← hcoef]
    exact oppositeWeakConstantTerm_eq_dynamicWeakCoefficientTensor_of_cocharacter_eq
      rq ξ (rq).oppositePresentation_hom τ hτ (π) (weakExpansion_sourceAdmissible (d := d) A)
      w' m (weakLeviPoint C m) rfl
  rw [hleft, hsum, hgamma]
  exact Finset.sum_congr rfl fun s _ => hbranch t q (lift s) A hA (hr s)
    hP hPbar (hB s) (E s) v w hw m (u : rationalPoints G)

omit [Finite (relativeWeylGroup i)] [∀ p, IsAffine (T p).X.left]
  [∀ p, (rationalPoints.map (a p)).range.Normal] in
include hi in
set_option maxHeartbeats 1600000 in
/-- The branch coefficient at the regular branch continuation as the opposite integrand of the
compared opposite value (`weakBranchCoefficient_eq_oppositeIntegrand`). -/
private theorem branchSummand_key (n : C.Lift t q) (hA : IsNormalizerRegular A.val.obj)
    (h : RegularRepresentative C n hi A)
    (hB : (Tw (weakJacquetBranch C n A)).IsAdmissible)
    (E : (π).representation.Equiv ((J).obj (Tw (weakJacquetBranch C n A))).representation)
    (v : Sections t) (w : CoefficientTensor (π))
    (hw : coefficientTensorMap (π) w =
      C.componentCoefficient t v (GlobalSynthesis.componentOrbitPoint a ha mu t A))
    (m : levi q) (hmem : m.val ∈ dynM ((C.presentation t.1).hom ≫
      (G.innerIso (compactPoint (C.centralizer_le t.1) K₀ n : rationalPoints G)).hom))
    (x : rationalPoints G) :
    type_of% (weakBranchCoefficient_eq_oppositeIntegrand C n A hi hP hPbar hA
      (weakBranchOriginal_existsRegular C n A hi h).choose
      (weakBranchOriginal_existsRegular C n A hi h).choose_spec
      (regularBranchForward_regular C A hP hPbar hi n h) hB E
      (conjugateNormalization (representativeNormalization (chosenLeviModel t.1)
        (C.presentation t.1) (base a ha mu t) (C.normalization t) A)
        (compactPoint (C.centralizer_le t.1) K₀ n : rationalPoints G))
      (comparedOppositeValue C n A v) w
      ((comparedOppositeValue_coefficient C A hi n v).trans hw.symm)
      (weakLeviPoint C m) ⟨m.val, hmem⟩ rfl x) :=
  weakBranchCoefficient_eq_oppositeIntegrand C n A hi hP hPbar hA
    (weakBranchOriginal_existsRegular C n A hi h).choose
    (weakBranchOriginal_existsRegular C n A hi h).choose_spec
    (regularBranchForward_regular C A hP hPbar hi n h) hB E
    (conjugateNormalization (representativeNormalization (chosenLeviModel t.1)
      (C.presentation t.1) (base a ha mu t) (C.normalization t) A)
      (compactPoint (C.centralizer_le t.1) K₀ n : rationalPoints G))
    (comparedOppositeValue C n A v) w
    ((comparedOppositeValue_coefficient C A hi n v).trans hw.symm)
    (weakLeviPoint C m) ⟨m.val, hmem⟩ rfl x

omit [Finite (relativeWeylGroup i)] [∀ p, IsAffine (T p).X.left]
  [∀ p, (rationalPoints.map (a p)).range.Normal] in
include hi in
set_option maxHeartbeats 1600000 in
/-- Each Weyl summand of the branch expansion is the corresponding summand of the weak term:
the branch coefficient is the opposite integrand of the compared opposite value, whose
coefficient is the orbit coefficient of `v`. -/
private theorem branchSummandComparison : BranchSummandComparison C hi := by
  intro t q n A hA h hP hPbar hB E v w hw m x
  have hmem : m.val ∈ dynM ((C.presentation t.1).hom ≫
      (G.innerIso (compactPoint (C.centralizer_le t.1) K₀ n : rationalPoints G)).hom) := by
    change m.val ∈ (Dynamic.centralizer _).rationalPointSubgroup
    rw [← ((C.presentation q).levi_eq.symm.trans (WeylComparison.targetParabolic
      (C.presentation t.1) (C.presentation q) (d t.1) (d q) (C.centralizer_le t.1) n
      (C.sameCompact t.1 q)).centralizer_eq)]
    exact m.property
  kexact congrArg (HMul.hMul (SourceConstants.gammaReal (C.presentation t.1) K₀ hK₀ : ℂ)⁻¹)
    (branchSummand_key C A hP hPbar hi n hA h hB E v w hw m hmem x)

end Assembly

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections WeylDescent InvariantComparison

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

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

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
  [∀ p, BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p))]
  [∀ p, IsAffine (T p).X.left] [∀ p, (rationalPoints.map (a p)).range.Normal]
  (hindex : ∀ p, (RenardCartan.splitValuationImage (a p)).FiniteIndex)
  (Q : ∀ t : RationalSemistandardTheta.{u, uV} a ha mu,
    OrbitPacketData (C.presentation t.1) (base a ha mu t))
  {K : OpenSubgroup (rationalPoints G)}
  (hK : IsCompact (K : Set (rationalPoints G)))
  {ν : cocharacterLattice S}
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] (ρ : MatrixRepresentation G (Fin N))
  (hi : IsMaximalSplitTorus i)

/-- **Waldspurger VI.4.1(ii), equation (6), in the common-Levi case.** At almost every orbit
point and every point of the radical of `q`, the weak term is the finite Weyl sum of the
summands `commonLeviWeakIntertwiningSummand`. -/
theorem commonLeviWeakTermIntertwiningExpansion :
    CommonLeviWeakTermIntertwiningExpansionStatement C hindex Q hK hPK ρ hi :=
  weakExpansion_of_branchComparison C hi hindex Q hK hPK ρ (branchSummandComparison C hi)

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
