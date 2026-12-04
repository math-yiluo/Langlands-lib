import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardWavePacketWeakRepresentativeLimit
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceDensityTransportReduction
import Langlands.Representation.Plancherel.DynamicCommonLeviScalarAdmissibleProof
import Langlands.Representation.Plancherel.SpecialCompactCommonLeviSplittingProof

/-! # The orbit density through the target opposite scalar -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 3200000

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj NNReal
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Haar Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing

open WeylOrbits WeylSections InvariantComparison
open DynamicOppositeStandardIntertwining (normCharacters radical_isClosed)
open RationalPlancherelDensity

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsAffine
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarIsTopologicalGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarT2Space2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarLocallyCompactSpace
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarSecondCountableTopology2
  DynamicOppositeCanonicalScalar.centralizerClosedImmersion
  DynamicOppositeCanonicalScalar.centralizerAffine
  DynamicOppositeCanonicalScalar.centralizerFiniteType
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarTopologicalSpace2
  DynamicOppositeCanonicalScalar.dynamicOppositeCanonicalScalarNonarchimedeanGroup2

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

variable {t : Theta} {q : SemistandardSpectralIndex i}
  (n : C.Lift t q) (A : Representatives a ha mu t)

set_option hygiene false in
local notation "r" => C.presentation t.1
set_option hygiene false in
local notation "r'" => C.presentation q
set_option hygiene false in
local notation "Kd" => (d t.1).compact
set_option hygiene false in
local notation "hK" => (d t.1).isCompact
set_option hygiene false in
local notation "hP" => C.centralizer_le t.1
set_option hygiene false in
local notation "g" => (compactPoint hP Kd n : rationalPoints G)
set_option hygiene false in
set_option quotPrecheck false in
local notation "χg" => ((r).hom ≫ (G.innerIso g).hom)
set_option hygiene false in
local notation "Bg" => conjugateRepresentation (r).hom g (WeylComparison.dynamicInducing r A.val.obj)
set_option hygiene false in
local notation "hζ" => (WeylComparison.targetParabolic r r' (d t.1) (d q) hP n
  (C.sameCompact t.1 q)).centralizer_eq
set_option hygiene false in
local notation "Bζ" => changeRepresentation χg (r').hom hζ Bg

/-- The identity-conjugated inducing object is the literal pullback of the
representative, up to the identity linear map. -/
def literalDynamicInducingEquiv :
    (SmoothRep.pullback (r).literalLeviHomeomorph A.val.obj).representation.Equiv
      (WeylComparison.dynamicInducing r A.val.obj).representation :=
  Representation.Equiv.mk (LinearEquiv.refl ℂ A.val.obj) fun h => by
    have hpt : (r).literalLeviHomeomorph h =
        conjugationEquiv 1 (WeylComparison.reverseLeviMembership r) h := by
      apply Subtype.ext
      change (h : rationalPoints G) = (1 : rationalPoints G)⁻¹ * h * 1
      simp
    change A.val.obj.representation ((r).literalLeviHomeomorph h) =
      A.val.obj.representation (conjugationEquiv 1 (WeylComparison.reverseLeviMembership r) h)
    rw [hpt]

variable (Q : ∀ t : Theta, OrbitPacketData (C.presentation t.1) (base a ha mu t))

/-- **The density at an orbit representative through the target scalar.**
At a special compact common to all the data, the density at the class of `A`
is the Plancherel constant times the value at the trivial character of the
inverse canonical scalar of the conjugated representation, for the target
cocharacter and the comparison compact. -/
theorem componentDensity_eq_targetScalar
    {L : OpenSubgroup (rationalPoints G)} {ν : cocharacterLattice S}
    (hν : IsGenericCocharacter i ν) (hi : IsMaximalSplitTorus i)
    (hsrc : SourceCompactCompatibility hG a ha mu d C.presentation Q (nu := ν) (K := L))
    (hPK' : ∀ x : rationalPoints G, ∃ p : DynamicOppositeStandardIntertwining.parabolic (r').hom,
      ∃ k : Kd, x = (p : rationalPoints G) * (k : rationalPoints G))
    (hOppK' : ∀ x : rationalPoints G,
      ∃ p : DynamicOppositeStandardIntertwining.oppositeParabolic (r').hom,
      ∃ k : Kd, x = (p : rationalPoints G) * (k : rationalPoints G))
    (P' : OppositeScalarData (r').hom (Q t).reflection (Q t).centralCharacters hG Kd hK
      hPK' hOppK' Bζ) :
    ∃ hreg : RationalFunctionUnitaryRegular
        (DynamicOppositeStandardIntertwining.parameterScheme (r').hom)
        (DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive (r').hom hG)
        P'.scalar⁻¹,
      GlobalForm.componentDensity hG a ha mu C.presentation Q t
          (GlobalSynthesis.componentOrbitPoint a ha mu t A) =
        (plancherelDensityConstant i (r).cocharacter (Q t).compact (Q t).isCompact : ℂ) *
          rationalUnitaryValue (DynamicOppositeStandardIntertwining.parameterScheme (r').hom)
            (DynamicOppositeStandardIntertwining.parameterScheme_isConnectedReductive
              (r').hom hG) P'.scalar⁻¹ hreg 1 := by
  have : Smooth G.X.hom := hG.smooth
  have hh := hsrc.1
  have hW := hh.2.2.1
  have hF := hh.2.2.2
  have hKL : Kd = L := hsrc.2.1 t.1
  have hQL : (Q t).compact = L := hsrc.2.2 t
  have hnK : (n.val : rationalPoints G) ∈ L := hKL ▸ n.property.1
  have hgQ : (n.val : rationalPoints G) ∈ (Q t).compact := hQL ▸ hnK
  have hcent := WeylOrbits.conjugateAnchor_eq (C.centralizer_le t.1) (d t.1).compact n
    (C.presentation t.1).hom (C.presentation t.1).levi_eq
  have hM : Dynamic.centralizer (r').hom =
      Dynamic.centralizer ((r).hom ≫ (G.innerIso (n.val : rationalPoints G)).hom) :=
    (r').levi_eq.trans hcent.symm
  have hs : StandardIntertwining.CommonLeviSplitting.IsCommonLeviSplitting (Q t).compact
      ((r).hom ≫ (G.innerIso (n.val : rationalPoints G)).hom) (r').hom := by
    rw [hQL]
    exact SourceConstants.isCommonLeviSplitting_of_conjugate_centralizer
      StandardIntertwining.CommonLeviSplitting.specialCompactSplitsAlong
      hG hi hν L hW hF n.val (r).cocharacter (r').cocharacter hM
  have hsqA : IsSquareIntegrableModCentralSubgroup ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) A.val.obj.representation
      (mu t.1) :=
    unitaryOrbitRepresentative_isDiscreteSeries (chosenLeviModel t.1).normCharacters
      (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1)
      (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1)
        t.2) A
  let e₁ := conjugationEquiv (1 : rationalPoints G) (WeylComparison.reverseLeviMembership r)
  obtain ⟨Pt⟩ : Nonempty (OppositeScalarData (r).hom (Q t).reflection
      (Q t).centralCharacters hG (Q t).compact (Q t).isCompact (Q t).factorization
      (Q t).oppositeFactorization (SmoothRep.pullback e₁ A.val.obj)) :=
    OppositeScalarData.nonempty_pullback (Q t).reflection (Q t).centralCharacters
      (Q t).isCompact (Q t).factorization (Q t).oppositeFactorization
      e₁ A.val.obj A.val.property.1
      ((chosenLeviModel t.1).splitCenter (a t.1))
      ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsqA
  obtain ⟨hregt, hdt⟩ := SourceForm.orbitDensity_representative hG (chosenLeviModel t.1)
    (C.presentation t.1) (a t.1) (ha t.1) (mu t.1)
    (orbitRepresentative (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel t.1) (a t.1) (ha t.1) (mu t.1) t.2)
    (Q t) A (SmoothRep.pullback e₁ A.val.obj) (literalDynamicInducingEquiv C A) Pt
  obtain ⟨hreg', hval⟩ := rationalUnitaryValue_conjugate_change
    conditionalDynamicCommonLeviScalarAdmissible (r).hom (r').hom (Q t).reflection
    (Q t).centralCharacters hG (n.val : rationalPoints G) hM (Q t).compact Kd (Q t).isCompact hK
    (hKL.trans hQL.symm) hgQ hs (Q t).factorization (Q t).oppositeFactorization hPK' hOppK'
    e₁ A.val.obj A.val.property.1 ((chosenLeviModel t.1).splitCenter (a t.1))
    ((chosenLeviModel t.1).splitCenter_le_center (a t.1) (ha t.1)) (mu t.1) hsqA Pt P' hregt
  exact ⟨hreg', hdt.trans (congrArg (fun z => _ * z) hval.symm)⟩

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
