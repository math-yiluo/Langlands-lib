import Langlands.Stabilization.Local.WeightedPadic.PacketAsymptotics
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourcePlancherelProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCompactHeightAdaptationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardComparisonDataAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardPacketsAt
import Langlands.Global.AdelicRestrictionSplitCentreCanonical

/-! # Ordinary packet resolution of a test on a twisted source space -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
open Endoscopy.SimultaneousTransfer HarishChandraSchwartz
open RationalSemistandard RationalSemistandard.FourierInversion RationalSourceFourierData

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean
attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem exists_data {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (hG : IsConnectedReductive G) :
    ∃ s : RationalSourceFourierData.{0,0} G,
      WeakExpansion.IsSpecialVertexCompact s.nuT s.maximal s.compact ∧
      ∀ p, s.quotientHaar p = (chosenLeviModel p).sourceQuotientHaar
        (s.centerInclusion p) s.compact s.compact_isCompact := by
  let := hG.smooth
  let := hG.connectedSpace
  obtain ⟨S, i, ν, hi, hν⟩ := RationalPointFamily.exists_maximalSplitTorus_genericCocharacter hG
  obtain ⟨K, hK, hv, hProd, hbasis, hcover, _⟩ := hasSpecialPacketCompact hi ν hG hν
  let hPK := isIwasawaPair_of_pointProductEqualities (hProd.2.2.1 ∅ (Set.empty_subset _))
  have ⟨hspecial, hcompact⟩ :
      BruhatTits.SpecialCompact.SpecialCompactProperties F i ν K.toSubgroup ∧
        WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, hprops, hKx⟩ := hv
    have hspecial : BruhatTits.SpecialCompact.SpecialCompactProperties F i ν K.toSubgroup :=
      hKx ▸ hprops
    exact ⟨hspecial, ⟨hspecial.2.1, hi, Z, D, x, hA.omegaCompatible, hx, hKx⟩⟩
  obtain ⟨N, ρ₀, hρ₀⟩ := exists_isClosedSubgroup_fin_succ G
  obtain ⟨g, hρ, hKρ⟩ := rationalCompactHeightAdaptation F G (N + 1) ρ₀ hρ₀ K.toSubgroup hK
  let ρ := ρ₀.conjugate g
  let centers (p : SemistandardSpectralIndex i) :
      Σ T : CommGroupScheme (Spec (CommRingCat.of F)),
        {a : T.toGrp ⟶ (chosenLeviModel p).scheme // IsSplitComponent a} := by
    let L := (chosenLeviModel p).scheme
    let : IsAffineHom L.X.hom := (chosenLeviModel p).reductive.isAffineHom
    let : IsAffine L.X.left := isAffine_of_isAffineHom L.X.hom
    let := (chosenLeviModel p).reductive.smooth
    let : LocallyOfFiniteType L.X.hom := inferInstance
    apply Classical.choice
    obtain ⟨T, a, ha⟩ := exists_isSplitComponent L
    exact ⟨⟨T, a, ha⟩⟩
  let T (p : SemistandardSpectralIndex i) := (centers p).1
  let a (p : SemistandardSpectralIndex i) := (centers p).2.val
  have ha (p : SemistandardSpectralIndex i) : IsSplitComponent (a p) :=
    (centers p).2.property
  let hAff (p : SemistandardSpectralIndex i) : IsAffine (T p).X.left := by
    let := (ha p).1.1.1.isAffineHom
    exact isAffine_of_isAffineHom (T p).toGrp.X.hom
  let hNormal (p : SemistandardSpectralIndex i) : ((chosenLeviModel p).splitCenter (a p)).Normal :=
    Subgroup.normal_of_le_center ((chosenLeviModel p).splitCenter_le_center (a p) (ha p))
  let hRange (p : SemistandardSpectralIndex i) : (rationalPoints.map (a p)).range.Normal :=
    Subgroup.normal_of_le_center (ha p).isCentralSplitTorus.isCentral.range_le_center
  let hMeas (p : SemistandardSpectralIndex i) :
      MeasurableSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := borel _
  let hBorel (p : SemistandardSpectralIndex i) :
      BorelSpace (levi p ⧸ (chosenLeviModel p).splitCenter (a p)) := ⟨rfl⟩
  let mu (p : SemistandardSpectralIndex i) :=
    (chosenLeviModel p).sourceQuotientHaar (a p) K hK
  let hHaar (p : SemistandardSpectralIndex i) : (mu p).IsHaarMeasure :=
    (chosenLeviModel p).sourceQuotientHaar_isHaar (a p) K hK
  let hInv (p : SemistandardSpectralIndex i) : (mu p).IsInvInvariant :=
    (chosenLeviModel p).sourceQuotientHaar_isInvInvariant (a p) K hK (ha p)
  have hNormalized (p : SemistandardSpectralIndex i) :
      WavePacketPairing.SourceLeviQuotientHaar a mu (K := K) p :=
    (chosenLeviModel p).sourceQuotientHaar_normalized (a p) K hK
  let d := CompactData.atMinimalIwasawa hG hi hν hK hPK
  let rs (p : SemistandardSpectralIndex i) :=
    CocharacterPresentation.ofCoverage hG semistandardSpectralDynamicCoverage hi p
  let C : WeylSectionComparisonData.{0, 0} a ha mu d hG :=
    WeylSectionComparisonData.atSourceCompact a ha mu d hG rs (fun _ => rfl) hcompact
      hspecial.2.2.1 hNormalized
  have hIndex (p : SemistandardSpectralIndex i) :
      (RenardCartan.splitValuationImage (a p)).FiniteIndex :=
    finiteIndex_splitValuationImage_of_isSplitComponent (chosenLeviModel p).reductive (a p) (ha p)
  let Q := packetsAtCompact.{0,0} hG a ha mu rs K hK hProd.2.1
  let := sourceAmbientHaar_isMulRightInvariant hG hK
  have hsw := rationalXiSquareIntegrable_of_upperBound rationalXiUpperBound F G hG
    S i hi ν hν K.toSubgroup K.isOpen hK hbasis hcover
    K.toSubgroup K.isOpen hK hPK (N + 1) ρ hρ (RationalDynamicSource.ambientHaar K hK)
  have hT : ∀ (p : SemistandardSpectralIndex i)
      (A : IrreducibleAdmissibleRep.{0, 0, 0} (k := ℂ) (G := levi p)),
      IsSquareIntegrableModCentralSubgroup ((chosenLeviModel p).splitCenter (a p))
        ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) A.obj.representation (mu p) →
      HasTemperedCoefficients (rationalXi hK hPK) (rationalHeight (F := F) ρ)
        ((normalizedInductionFunctor (decomposition p) (isClosed_radical p)).obj
          A.obj).representation := fun p A hsq =>
    temperedInductionAt hK hPK ρ A _
      ((chosenLeviModel p).splitCenter_le_center (a p) (ha p)) (mu p)
      hG hi hν hspecial hρ hsq
  have hcont := rationalSourceComponentContinuity.{0,0} F G hG S i hi ν hν K hK hPK hv
    (N + 1) ρ hρ T a ha mu d (fun _ => rfl) (fun _ => rfl) hIndex C.presentation Q (fun _ => rfl)
  have hsynth := GlobalSynthesis.schwartzMembership_of_componentContinuity hG a ha mu d
    C.presentation hIndex Q K hK hK hPK ρ hcont
  let hδ := rationalSemistandardModularNormalization hG hi
  let s : RationalSourceFourierData.{0, 0} G := {
    reductive := hG
    torus := S
    iT := i
    maximal := hi
    nuT := ν
    generic := hν
    compact := K
    compact_isCompact := hK
    iwasawa := hPK
    dim := N + 1
    dim_nonempty := ⟨⟨0, Nat.zero_lt_succ N⟩⟩
    embedding := ρ
    embedding_closed := hρ
    compact_le_height := hKρ
    centerTorus := T
    centerTorus_affine := hAff
    centerInclusion := a
    splitComponent := ha
    centerNormal := hNormal
    rangeNormal := hRange
    quotientMeasurable := hMeas
    quotientBorel := hBorel
    quotientHaar := mu
    quotientHaar_haar := hHaar
    quotientHaar_inv := hInv
    compactData := d
    normalization := hδ
    tempered := hT
    squareIntegrableWeight := hsw
    comparison := C
    finiteIndex := hIndex
    packets := Q
    schwartzMembership := hsynth
    special := hspecial
    compactData_compact := fun _ => rfl
    packets_compact := fun _ => rfl
    sourceCompact := hcompact
    sourceQuotientHaar := hNormalized
  }
  exact ⟨s, hv, fun _ => rfl⟩

open HarmonicAnalysis

set_option maxRecDepth 4096 in
set_option maxHeartbeats 6000000 in
private theorem synthesis {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (s : RationalSourceFourierData.{0,0} G)
    (hv : WeakExpansion.IsSpecialVertexCompact s.nuT s.maximal s.compact)
    (hμ : ∀ p, s.quotientHaar p = (chosenLeviModel p).sourceQuotientHaar
        (s.centerInclusion p) s.compact s.compact_isCompact) (h : SchwartzBruhat (rationalPoints G)) :
    ∃ ψ : rationalSemistandardThetaInvariantSections s.comparison,
      ψ.val.val = s.fourierFamily (rationalSchwartzOfTestFunction s.compact.isOpen
        s.compact_isCompact s.iwasawa s.embedding h) ∧
      ∀ y, h y = ∑ t ∈ ψ.val.property.2.toFinset,
        (GlobalSynthesis.sourceWeight s.reductive s.comparison.presentation s.compact
          s.compact_isCompact t.1 : ℂ) *
        GlobalSynthesis.componentPacket s.reductive s.centerInclusion s.splitComponent
          s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets t
          (rationalSemistandardThetaComponent s.centerInclusion s.splitComponent s.quotientHaar
            s.compactData t ψ.val) y := by
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  have hinv := rationalSourcePlancherel.{0,0}.2.1 F G s.reductive s.torus s.iT s.maximal
    s.nuT s.generic s.compact s.compact_isCompact s.iwasawa hv s.dim s.embedding s.embedding_closed
    s.centerTorus s.centerInclusion s.splitComponent s.quotientHaar s.compactData
    s.compactData_compact hμ s.finiteIndex s.comparison s.packets s.packets_compact
  have hsurj := rationalSourcePlancherel.{0,0}.2.2.1 F G s.reductive s.torus s.iT s.maximal
    s.nuT s.generic s.compact s.compact_isCompact s.iwasawa hv s.dim s.embedding s.embedding_closed
    s.centerTorus s.centerInclusion s.splitComponent s.quotientHaar s.compactData
    hμ s.finiteIndex s.comparison s.packets s.schwartzMembership s.special s.compactData_compact
    s.packets_compact
  obtain ⟨hn, hdense⟩ := rationalSemistandardDensitySign s.reductive s.maximal s.centerInclusion
    s.splitComponent s.quotientHaar s.comparison.presentation s.packets
  let g := rationalSchwartzOfTestFunction s.compact.isOpen s.compact_isCompact s.iwasawa
    s.embedding h
  obtain ⟨ψ, hψ⟩ := hsurj g
  refine ⟨ψ, ?_, fun y => ?_⟩
  · have e := fourierFamily_invariantSynthesis s.reductive s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData s.finiteIndex s.comparison s.packets s.compact_isCompact
      s.iwasawa s.embedding s.maximal s.generic s.special s.compactData_compact s.packets_compact
      s.schwartzMembership s.squareIntegrableWeight s.normalization s.tempered s.sourceCompact
      s.sourceQuotientHaar hn hdense hinv ψ
    rw [hψ] at e
    exact e.symm
  · change g y = _
    rw [← hψ]
    exact GlobalSynthesis.weightedSynthesis_apply s.reductive s.centerInclusion s.splitComponent
      s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets
      s.compact s.compact_isCompact ψ.val y

private theorem small_resolution {X : SourceSpace F} {Θ : Type*}
    (P : Θ → Projection X) (hp : ∀ t, IsPacket X (P t))
    (s : SchwartzBruhat (rationalPoints X.G) → Finset Θ)
    (hv : ∀ h t, (P t).visible h → t ∈ s h)
    (hs : ∀ h y, h y = ∑ t ∈ s h, (P t).value h y) :
    ∃ (I : Type) (A : I → Projection X), (∀ i, IsPacket X (A i)) ∧
      ∀ h, ∃ r : Finset I, (∀ i ∉ r, ¬(A i).visible h) ∧
        ∀ y, h y = ∑ i ∈ r, (A i).value h y := by
  let U : Set Θ := ⋃ h, (s h : Set Θ)
  let : Small.{0} (SchwartzBruhat (rationalPoints X.G)) := by
    refine small_of_injective
      (f := fun h : SchwartzBruhat (rationalPoints X.G) =>
        fun n => h (TopologicalSpace.denseSeq (rationalPoints X.G) n)) ?_
    intro h g he
    exact Subtype.ext ((TopologicalSpace.denseRange_denseSeq (rationalPoints X.G)).equalizer
      h.continuous g.continuous he)
  let : ∀ h, Small.{0} (s h : Set Θ) := fun h =>
    small_of_injective (Fintype.equivFin ↥(s h)).injective
  let : Small.{0} U := small_iUnion.{0} (fun h => (s h : Set Θ))
  let e := (equivShrink.{0} U).symm
  let j := fun i => (e i).val
  have hj : Function.Injective j := Subtype.val_injective.comp e.injective
  refine ⟨_, fun i => P (j i), fun i => hp _, fun h => ?_⟩
  refine ⟨(s h).preimage j hj.injOn, fun i hi hvi => ?_, fun y => ?_⟩
  · exact hi (Finset.mem_preimage.mpr (hv h _ hvi))
  · rw [hs h y]
    symm
    refine Finset.sum_bij (fun i _ => j i) (fun _ hi => Finset.mem_preimage.mp hi)
      (fun _ _ _ _ h => hj h) ?_ (fun _ _ => rfl)
    intro t ht
    obtain ⟨i, hi⟩ := e.surjective ⟨t, Set.mem_iUnion.mpr ⟨h, ht⟩⟩
    have he : j i = t := congrArg Subtype.val hi
    exact ⟨i, Finset.mem_preimage.mpr (he.symm ▸ ht), he⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 5000000 in
/-- Resolve every first test by ordinary packets on a small index type. -/
theorem ordinaryResolution : OrdinaryResolution := by
  intro F _ _ _ _ _ X
  obtain ⟨s, hv, hμ⟩ := exists_data X.D.reductive
  choose ψ hψ hsum using synthesis s hv hμ
  let Θ := RationalSemistandardTheta.{0,0} s.centerInclusion s.splitComponent s.quotientHaar
  let P : Θ → Projection X := fun t => {
    visible := fun h => (ψ h).val.val t ≠ 0
    value := fun h => (GlobalSynthesis.sourceWeight s.reductive s.comparison.presentation
      s.compact s.compact_isCompact t.1 : ℂ) •
      GlobalSynthesis.componentPacket s.reductive s.centerInclusion s.splitComponent
        s.quotientHaar s.compactData s.comparison.presentation s.finiteIndex s.packets t
        (rationalSemistandardThetaComponent s.centerInclusion s.splitComponent s.quotientHaar
          s.compactData t (ψ h).val)
  }
  refine small_resolution P (fun t => ?_) (fun h => (ψ h).val.property.2.toFinset)
    (fun h _ ht => (ψ h).val.property.2.mem_toFinset.mpr ht) hsum
  refine ⟨s, t, fun h => ⟨rationalSemistandardThetaComponent s.centerInclusion s.splitComponent
    s.quotientHaar s.compactData t (ψ h).val, ?_, Iff.rfl, rfl⟩⟩
  exact congrFun (hψ h) t

end Langlands.Stabilization.Local.WeightedPadic.TraceCriterion.KernelSpectrum
