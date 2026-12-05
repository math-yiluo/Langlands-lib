import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardStandardRechoice
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisInputs
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPacketRankInduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.StandardLeviPacketProperFaceExpansionProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardStandardPacketComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSourceModelComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiChangeMinimal
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModelSectionTopology
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModelSmoothComparisonProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSplitCenterIndependenceProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCentralFiberAdapter
import Langlands.Representation.Exponents.GeometricLemmaExponentTransfer

/-! # VI.3.1 component continuity at the source compact, transported from the standard Levi
subgroups -/

noncomputable section

set_option maxHeartbeats 1600000
set_option maxRecDepth 10000

universe u uV

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.Plancherel Langlands.Aubert.General
open Langlands.Plancherel.DynamicOppositeStandardIntertwining
open Langlands.Plancherel.DynamicOppositeCanonicalScalar

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.ComponentContinuityTransport

open ModelSectionTopology

attribute [local instance]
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
  rationalWeightsIsAffine rationalWeightsTopology rationalWeightsTopologicalGroup
  rationalWeightsT2Field rationalWeightsLocallyCompact rationalWeightsMeasurableSpace
  rationalWeightsBorelSpace rationalInducedSecondCountable rationalInducedT2
  rationalInducedNonarchimedean

attribute [local instance]
  standardLeviPlancherelWeightLeviClosed standardLeviPlancherelWeightLeviAffine
  standardLeviPlancherelWeightLeviTopology leviLocallyOfFiniteType
  SourceMeasure.modelAffineHom SourceMeasure.modelAffine SourceMeasure.modelSmooth
  SourceMeasure.modelFiniteType SourceMeasure.modelTopology SourceMeasure.modelNonarchimedean

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}


section Standard

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {xi : cocharacterLattice S} (hxi : IsGenericCocharacter i xi)
  (I : Finset (RationalPointFamily.SimpleRoot i xi))
  {zeta : cocharacterLattice S}
  (hzeta : IsStandardCocharacter i xi (RationalPointFamily.rootSet i xi I) zeta)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i xi ∅) (K : Subgroup (rationalPoints G)))

set_option hygiene false in
local notation "model" => standardLeviModel hG hi hxi I
set_option hygiene false in
local notation "M" => levi (standardIndex hG hi hxi I)

variable {B : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine B.X.left]
  (b : B.toGrp ⟶ (model).scheme) (hb : IsSplitComponent b)
  (hindex : (RenardCartan.splitValuationImage b).FiniteIndex)
  [nC : ((model).splitCenter b).Normal] [nR : (rationalPoints.map b).range.Normal]
  [mC : MeasurableSpace (M ⧸ (model).splitCenter b)] [bC : BorelSpace (M ⧸ (model).splitCenter b)]
  (mu : Measure (M ⧸ (model).splitCenter b)) [hm : mu.IsHaarMeasure]
  (pi : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M))
  (hsq : IsSquareIntegrableModCentralSubgroup ((model).splitCenter b)
    ((model).splitCenter_le_center b hb) pi.obj.representation mu)
  (q : OrbitPacketData (StandardSourceComparison.presentation hG hi hxi I hzeta) pi)
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option maxHeartbeats 3200000 in
/-- The standard-Levi continuity target gives a continuous lift of the actual source packet
for the standard Levi model and the standard compact picture. -/
theorem exists_standard_continuous
    (hstd : StandardLeviPlancherelWavePacketAtRankStatement.{u, uV} (F := F)
      (relativeRootRank i)) :
    ∃ synth : ModelSectionSpace (model) (standardCompactData hG hi hxi I hK hPK) pi →L[ℂ]
        RationalSchwartzSpace hK hPK rho,
      ∀ v g, synth v g = q.packetLinear (model) (standardCompactData hG hi hxi I hK hPK)
        b hb hindex mu hsq
        (ModelSectionSpace.toSections (model) (standardCompactData hG hi hxi I hK hPK) pi v) g := by
  have h := (@hstd S G _ _ i xi rfl hG hi hxi I zeta hzeta B _ b hb hindex nC nR pi mC bC mu hm hsq
    q.reflection q.centralCharacters q.compact q.isCompact q.factorization q.oppositeFactorization
    q.forward q.reverse q.forwardDomain q.reverseDomain q.forwardOpen q.forwardNonempty
    q.forwardContained q.reverseOpen q.reverseNonempty q.reverseContained q.irreducibleDomain
    q.irreducibleOpen q.irreducibleNonempty
    (StandardSourceComparison.standard_irreducible hG hi hxi I hzeta pi q)
    (StandardSourceComparison.standard_inverseRegular hG hi hxi I hzeta pi q)
    K hK hPK N _ rho).2
  obtain ⟨synth, hsynth⟩ := h
  refine ⟨synth, fun v g => ?_⟩
  refine (hsynth v g).trans ?_
  refine Eq.trans ?_ (StandardPacketComparison.packet_eq_standard hG hi hxi I hzeta hK hPK
    b hb hindex mu pi hsq q (ModelSectionSpace.toSections _ _ pi v) g).symm
  unfold StandardPacketComparison.standardPacket rationalInducedOrbitWavePacket
    Langlands.HarishChandraSchwartz.inducedOrbitWavePacket
  rfl

end Standard

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [LocallyOfFiniteType G.X.hom] in
/-- Equal weights give the same Schwartz space: the identity is a continuous linear map
between the two spaces that keeps every function. -/
theorem exists_spaceCongr {Ξ₁ Ξ₂ σ : rationalPoints G → ℝ} (h : Ξ₁ = Ξ₂) :
    ∃ e : Space Ξ₁ σ →L[ℂ] Space Ξ₂ σ, ∀ f g, e f g = f g := by
  subst h
  exact ⟨ContinuousLinearMap.id ℂ _, fun _ _ => rfl⟩

section ModelChange

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {xi : cocharacterLattice S} (hxi : IsGenericCocharacter i xi)
  (I : Finset (RationalPointFamily.SimpleRoot i xi))
  {zeta : cocharacterLattice S}
  (hzeta : IsStandardCocharacter i xi (RationalPointFamily.rootSet i xi I) zeta)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i xi ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option hygiene false in
local notation "model" => standardLeviModel hG hi hxi I
set_option hygiene false in
local notation "M" => levi (standardIndex hG hi hxi I)
set_option hygiene false in
local notation "dstd" => standardCompactData hG hi hxi I hK hPK

variable (m : LeviModel (standardIndex hG hi hxi I))
  {A : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
  (a : A.toGrp ⟶ m.scheme) (ha : IsSplitComponent a)
  (hindexA : (RenardCartan.splitValuationImage a).FiniteIndex)
  [(m.splitCenter a).Normal] [(rationalPoints.map a).range.Normal]
  [MeasurableSpace (M ⧸ m.splitCenter a)] [BorelSpace (M ⧸ m.splitCenter a)]
  (mu : Measure (M ⧸ m.splitCenter a)) [mu.IsHaarMeasure] [mu.IsInvInvariant]
  (pi : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := M))
  (hsq : IsSquareIntegrableModCentralSubgroup (m.splitCenter a)
    (m.splitCenter_le_center a ha) pi.obj.representation mu)
  (q : OrbitPacketData (StandardSourceComparison.presentation hG hi hxi I hzeta) pi)

set_option maxHeartbeats 3200000 in
/-- For an arbitrary Levi model of a standard index, the source packet at the standard
compact picture lifts continuously: change the model to the standard one. -/
theorem exists_model_continuous
    (hstd : StandardLeviPlancherelWavePacketAtRankStatement.{u, uV} (F := F)
      (relativeRootRank i))
    {nu : cocharacterLattice S} (hnu : IsGenericCocharacter i nu)
    (hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu
      (K : Subgroup (rationalPoints G)))
    (hq : q.compact = K) :
    ∃ synth : ModelSectionSpace m dstd pi →L[ℂ] RationalSchwartzSpace hK hPK rho,
      ∀ v g, synth v g = q.packetLinear m dstd a ha hindexA mu hsq
        (ModelSectionSpace.toSections m dstd pi v) g := by
  let b : A.toGrp ⟶ (model).scheme := a ≫ (m.schemeIso (model)).hom
  have hb : IsSplitComponent b := ha.comp_iso (m.schemeIso (model))
  have hindexB : (RenardCartan.splitValuationImage b).FiniteIndex :=
    finiteIndex_splitValuationImage_of_isSplitComponent (model).reductive b hb
  have hc : m.splitCenter a = (model).splitCenter b :=
    splitCenterChoiceIndependence _ m (model) A A a b ha hb
  let nC : ((model).splitCenter b).Normal :=
    Subgroup.normal_of_le_center ((model).splitCenter_le_center b hb)
  let nR : (rationalPoints.map b).range.Normal :=
    Subgroup.normal_of_le_center hb.isCentralSplitTorus.isCentral.range_le_center
  let mC : MeasurableSpace (M ⧸ (model).splitCenter b) := borel _
  have bC : BorelSpace (M ⧸ (model).splitCenter b) := ⟨rfl⟩
  have hsm := modelSmoothComparison.{u, uV} (F := F) (G := G) (i := i)
  obtain ⟨synthA, hA⟩ := exists_standard_continuous hG hi hxi I hzeta hK hPK b hb hindexB
    (SourceModelComparison.quotientModelHaar m (model) a b hc mu) pi
    (SourceModelComparison.squareIntegrable_modelHaar m (model) pi a ha b hb hc mu hsq) q rho
    hstd
  refine ⟨synthA.comp (sectionChangeCLM m (model) dstd pi hsm), fun v g => ?_⟩
  refine (hA _ g).trans ?_
  have h := ((SourceModelComparison.modelSourceComparison hG m (model)
    (StandardSourceComparison.presentation hG hi hxi I hzeta) dstd
    hsm pi a ha b hb hc mu hindexA hindexB hsq q).2 hi nu hnu K hK hspecial rfl hq
    (ModelSectionSpace.toSections m dstd pi v) (ModelSectionSpace.toSections m dstd pi v)).1
  exact congrFun h g

end ModelChange

section General

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {nu : cocharacterLattice S} (hnu : IsGenericCocharacter i nu)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))
  {p : SemistandardSpectralIndex i} (r : CocharacterPresentation hG p)
  (m : LeviModel p) (d : CompactData p)
  {A : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffine A.X.left]
  (a : A.toGrp ⟶ m.scheme) (ha : IsSplitComponent a)
  (hindexA : (RenardCartan.splitValuationImage a).FiniteIndex)
  [(m.splitCenter a).Normal] [(rationalPoints.map a).range.Normal]
  [MeasurableSpace (levi p ⧸ m.splitCenter a)] [BorelSpace (levi p ⧸ m.splitCenter a)]
  (mu : Measure (levi p ⧸ m.splitCenter a)) [mu.IsHaarMeasure] [mu.IsInvInvariant]
  (pi : IrreducibleAdmissibleRep.{0, u, uV} (k := ℂ) (G := levi p))
  (hsq : IsSquareIntegrableModCentralSubgroup (m.splitCenter a)
    (m.splitCenter_le_center a ha) pi.obj.representation mu)
  (q : OrbitPacketData r pi)

include hi hnu in
set_option maxHeartbeats 3200000 in
/-- For an arbitrary semistandard index with a cocharacter presentation, an arbitrary Levi
model and a compact picture at the source compact `K`, the source packet lifts continuously
to the Schwartz space of `K` and the generic chamber of `nu`. -/
theorem exists_continuous_of_presentation
    (hstd : StandardLeviPlancherelWavePacketAtRankStatement.{u, uV} (F := F)
      (relativeRootRank i))
    (hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i nu
      (K : Subgroup (rationalPoints G)))
    (hd : d.compact = K) (hq : q.compact = K) :
    ∃ synth : ModelSectionSpace m d pi →L[ℂ] RationalSchwartzSpace hK hPK rho,
      ∀ v g, synth v g = q.packetLinear m d a ha hindexA mu hsq
        (ModelSectionSpace.toSections m d pi v) g := by
  obtain ⟨xi, hxi, I, hzeta, hp⟩ := exists_standardIndex_eq hG hi hnu r
  subst hp
  have hPKxi : IsIwasawaPair (standardParabolicPoints i xi ∅) (K : Subgroup (rationalPoints G)) :=
    IsIwasawaPair.rationalChangeMinimal hG hi hnu hxi hPK
  have hdeq : d = standardCompactData hG hi hxi I hK hPKxi := by
    obtain ⟨c, hc, hproj, hfac⟩ := d
    change c = K at hd
    subst hd
    rfl
  subst hdeq
  obtain ⟨synth, hsynth⟩ := exists_model_continuous (hG := hG) (hi := hi) (hxi := hxi) (I := I)
    (hzeta := hzeta) (hK := hK) (hPK := hPKxi) (rho := rho) (m := m) (a := a) (ha := ha)
    (hindexA := hindexA) (mu := mu) (pi := pi) (hsq := hsq) (q := q) hstd hnu hspecial hq
  obtain ⟨e, he⟩ := exists_spaceCongr (σ := rationalHeight (F := F) rho)
    (funext fun g => rationalXi_changeMinimal hG hi hnu hxi K.isOpen hK hPK hPKxi g)
  exact ⟨e.comp synth, fun v g => (he _ g).trans (hsynth v g)⟩

end General

section Global

variable (hG : IsConnectedReductive G)
  {T : SemistandardSpectralIndex i → CommGroupScheme (Spec (CommRingCat.of F))}
  [∀ t, IsAffine (T t).X.left]
  (a : ∀ t, (T t).toGrp ⟶ (chosenLeviModel t).scheme)
  (ha : ∀ t, IsSplitComponent (a t))
  [∀ t, ((chosenLeviModel t).splitCenter (a t)).Normal]
  [∀ t, (rationalPoints.map (a t)).range.Normal]
  [∀ t, MeasurableSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  [∀ t, BorelSpace (levi t ⧸ (chosenLeviModel t).splitCenter (a t))]
  (mu : ∀ t, Measure (levi t ⧸ (chosenLeviModel t).splitCenter (a t)))
  [∀ t, (mu t).IsHaarMeasure] [∀ t, (mu t).IsInvInvariant]
  (d : ∀ t : SemistandardSpectralIndex i, CompactData t)
  (rs : ∀ t : SemistandardSpectralIndex i, CocharacterPresentation hG t)
  (hindex : ∀ t, (RenardCartan.splitValuationImage (a t)).FiniteIndex)
  (Q : ∀ theta : RationalSemistandardTheta.{u, uV} a ha mu,
    OrbitPacketData (rs theta.1)
      (orbitRepresentative (chosenLeviModel theta.1) (a theta.1) (ha theta.1)
        (mu theta.1) theta.2))
  {nu : cocharacterLattice S}
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i nu ∅) (K : Subgroup (rationalPoints G)))
  {N : ℕ} [Nonempty (Fin N)] (rho : MatrixRepresentation G (Fin N))

set_option maxHeartbeats 3200000 in
/-- VI.3.1 component continuity at the source compact, from the standard-Levi continuity
target at the relative rank of `G` and the model independence of the source packets. -/
theorem componentContinuity_of
    (hstd : StandardLeviPlancherelWavePacketAtRankStatement.{u, uV} (F := F)
      (relativeRootRank i)) :
    GlobalSynthesis.ComponentContinuityStatement hG a ha mu d rs hindex Q K hK hPK rho := by
  intro hi hnu hspecial hd hQ theta
  exact exists_continuous_of_presentation hG hi hnu hK hPK rho (rs theta.1)
    (chosenLeviModel theta.1) (d theta.1) (a theta.1) (ha theta.1) (hindex theta.1)
    (mu theta.1) _
    (orbitRepresentative_isSquareIntegrable (chosenLeviModel theta.1) (a theta.1)
      (ha theta.1) (mu theta.1) theta.2)
    (Q theta) hstd hspecial (hd theta.1) (hQ theta)

end Global

set_option maxHeartbeats 3200000 in
/-- Waldspurger, Proposition VI.3.1 at the source compact: every component wave packet is a
continuous linear map from the orbit-section space to the Schwartz space. The standard-Levi
form is `standardLeviPlancherelWavePacketAtRank`; the model independence of the source
packets is `SourceModelComparison.modelSourceComparison`. -/
theorem _root_.Langlands.HarishChandraSchwartz.rationalSourceComponentContinuity :
    RationalSourceComponentContinuityStatement.{u, uV} := by
  intro F _ _ _ _ G _ _ hG S i _ ν _ K hK hPK _ N _ ρ _ T _ a ha _ _ _ _ mu _ _ d _ _
    hindex rs Q _
  exact componentContinuity_of hG a ha mu d rs hindex Q hK hPK ρ
    (standardLeviPlancherelWavePacketAtRank _)

end Langlands.HarishChandraSchwartz.RationalSemistandard.ComponentContinuityTransport
