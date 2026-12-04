import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearSourcePlancherelRealization
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearIntegralCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.GeneralLinearPacketCompactProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCompactHeightAdaptationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardComparisonDataAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardDensitySignProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardSurjectivityEquivalence
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardThetaFixedFiniteness
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardNormalLevelFixedComparisonProof
import Langlands.GroupScheme.Rational.SemistandardSpectralFinitenessProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardModularNormalizationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardPacketsAt
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalOrbitCentralFiberAdapter
import Langlands.Global.AdelicRestrictionSplitCentreCanonical
import Langlands.Representation.Plancherel.ParabolicCharacterDecayProof

/-! # The Plancherel realization at the integral compact of `GL_n` -/

noncomputable section

universe u uV

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.Aubert.General Langlands.GroupScheme Langlands.Plancherel

namespace Langlands.HarishChandraSchwartz

open RationalSemistandard RationalSemistandard.FourierInversion

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

namespace RationalSourceFourierData

attribute [local instance] dim_nonempty centerTorus_affine centerNormal rangeNormal
  quotientMeasurable quotientBorel quotientHaar_haar quotientHaar_inv

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
private theorem plancherelStatement_of_statements
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (s : RationalSourceFourierData.{u, uV} G)
    (hVIII : RationalDiscreteSeriesOrbitFinitenessStatement.{u, uV})
    (hiso : SynthesisIsometry.SynthesisIsometryStatement s.reductive s.centerInclusion
      s.splitComponent s.quotientHaar s.compactData s.finiteIndex s.comparison s.packets
      s.compact_isCompact s.iwasawa s.embedding)
    (hinv : SynthesisInverse.SynthesisInverseStatement s.reductive s.centerInclusion
      s.splitComponent s.quotientHaar s.compactData s.finiteIndex s.comparison s.packets
      s.compact_isCompact s.iwasawa s.embedding)
    (hsurj : SynthesisSurjectivityStatement s.reductive s.maximal s.generic s.compact_isCompact
      s.iwasawa s.embedding s.centerInclusion s.splitComponent s.quotientHaar s.compactData
      s.comparison s.finiteIndex s.packets s.compact s.compact_isCompact s.schwartzMembership
      s.special s.compactData_compact s.packets_compact)
    (hchar :
      haveI := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
      CharacterInversionStatement s.reductive s.maximal s.generic s.compact_isCompact s.iwasawa
        s.embedding s.squareIntegrableWeight s.centerInclusion s.splitComponent s.quotientHaar
        s.compactData s.tempered s.comparison s.finiteIndex s.packets s.compact s.compact_isCompact) :
    s.PlancherelStatement := by
  let := sourceAmbientHaar_isMulRightInvariant s.reductive s.compact_isCompact
  obtain ⟨hn, hdense⟩ := rationalSemistandardDensitySign s.reductive s.maximal s.centerInclusion
    s.splitComponent s.quotientHaar s.comparison.presentation s.packets
  have hleft := fourierFamily_invariantSynthesis s.reductive s.centerInclusion s.splitComponent
    s.quotientHaar s.compactData s.finiteIndex s.comparison s.packets s.compact_isCompact
    s.iwasawa s.embedding s.maximal s.generic s.special s.compactData_compact s.packets_compact
    s.schwartzMembership s.squareIntegrableWeight s.normalization s.tempered s.sourceCompact
    s.sourceQuotientHaar hn hdense hinv
  have hinj := SynthesisInverse.invariantSynthesis_injective s.reductive s.centerInclusion
    s.splitComponent s.quotientHaar s.compactData s.finiteIndex s.comparison s.packets
    s.compact_isCompact s.iwasawa s.embedding s.maximal semistandardSpectralFiberFiniteness
    s.generic s.special s.compactData_compact s.packets_compact s.schwartzMembership
    s.squareIntegrableWeight s.normalization s.tempered s.sourceCompact s.sourceQuotientHaar
    hn hdense hinv
  have hfour := fourierInversion_of_synthesisSurjectivity s.reductive s.centerInclusion
    s.splitComponent s.quotientHaar s.compactData s.finiteIndex s.comparison s.packets
    s.compact_isCompact s.iwasawa s.embedding s.maximal s.generic s.special s.compactData_compact
    s.packets_compact s.schwartzMembership s.squareIntegrableWeight s.normalization s.tempered
    s.sourceCompact s.sourceQuotientHaar hn hdense hinv hsurj
  have hisom := hiso s.maximal semistandardSpectralFiberFiniteness s.generic s.special
    s.compactData_compact s.packets_compact s.schwartzMembership s.sourceCompact
    s.sourceQuotientHaar s.squareIntegrableWeight hn
  have hlocal := allLeviOrbitFiniteness_of_global (i := s.iT) hVIII
  have hfactor (p : SemistandardSpectralIndex s.iT) (x : rationalPoints G) :
      ∃ y : parabolic p, ∃ k : s.compact, x = (y : rationalPoints G) * (k : rationalPoints G) := by
    obtain ⟨y, k, rfl⟩ := (s.compactData p).factorization x
    exact ⟨y, ⟨k.val, s.compactData_compact p ▸ k.property⟩, rfl⟩
  have hcomp := rationalSemistandardNormalLevelFixedComparison_of_factorization s.compact hfactor
  have hfixed := finite_rationalSemistandardThetaFixed s.centerInclusion s.splitComponent
    s.quotientHaar s.compact s.compact_isCompact
    (semistandardSpectralFiniteness F G s.reductive s.torus s.iT s.maximal) hcomp hlocal
  exact ⟨⟨hinj, hsurj⟩, hisom, hleft, hfour, hchar, hlocal,
    fun H => hfixed H.toSubgroup H.1.isOpen H.2⟩

end RationalSourceFourierData

set_option maxRecDepth 4096 in
set_option maxHeartbeats 8000000 in
/-- The Plancherel formula and orbit finiteness statements give the
realization at the standard integral compact of `GL_n`. -/
theorem generalLinearSourcePlancherelRealizationReduction :
    GeneralLinearSourcePlancherelRealizationReductionStatement.{u, uV} := by
  intro hGL hVIII F _ _ _ _ n ν hstrict
  dsimp only
  let G := GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)
  let S := splitTorus.commGroupScheme (Spec (CommRingCat.of F)) (ULift (Fin n))
  let i := GeneralLinear.diagonalTorus (Fin n) (CommRingCat.of F)
  have hG : IsConnectedReductive G := isConnectedReductive_generalLinear F (Fin n)
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let := hG.smooth
  let := hG.connectedSpace
  let : LocallyOfFiniteType G.X.hom := inferInstance
  have hi : IsMaximalSplitTorus i := GeneralLinear.isMaximalSplitTorus_diagonalTorus (n := Fin n) F
  have hν : IsGenericCocharacter i ν :=
    (GeneralLinear.isGenericCocharacter_diagonalTorus_iff F ν).mpr hstrict.injective
  obtain ⟨K, hIntegral, hK, hVertex, hProd, _⟩ := generalLinearPacketCompact F n ν hstrict
  obtain ⟨hspecial, hPK, _⟩ := generalLinearIntegralCompact F n ν hstrict
  rw [← hIntegral] at hspecial hPK
  have hcompact : WaldspurgerSourceNormalization.IsSourceCompactAt i K.toSubgroup := by
    let : Mono i.hom.hom.left := hi.isSplitSubtorus.mono
    obtain ⟨Z, D, hA, _, x, hx, _, hKx⟩ := hVertex
    exact ⟨hspecial.2.1, hi, Z, D, x, hA.omegaCompatible, hx, hKx⟩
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
  let C : WeylSectionComparisonData.{u, uV} a ha mu d hG :=
    WeylSectionComparisonData.atSourceCompact a ha mu d hG rs (fun _ => rfl) hcompact
      hspecial.2.2.1 hNormalized
  have hIndex (p : SemistandardSpectralIndex i) :
      (RenardCartan.splitValuationImage (a p)).FiniteIndex :=
    finiteIndex_splitValuationImage_of_isSplitComponent (chosenLeviModel p).reductive (a p) (ha p)
  let Q := packetsAtCompact hG a ha mu rs K hK hProd.2.1
  obtain ⟨_, _, _, _, hpl⟩ := hGL F n ν hstrict K hIntegral
  obtain ⟨hiso, hinv, ⟨hsynth, hsurj⟩, hT, hsw, hchar⟩ :=
    hpl (N + 1) ρ hρ T a ha mu d (fun _ => rfl) (fun _ => rfl) hIndex C Q (fun _ => rfl)
  let hδ := rationalSemistandardModularNormalization hG hi
  let s : RationalSourceFourierData.{u, uV} G := {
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
  refine ⟨s, rfl, rfl, rfl, hIntegral, hVertex,
    rationalLocalDiscreteSeriesOrbitFiniteness_of_global hVIII G hG, ?_⟩
  exact s.plancherelStatement_of_statements hVIII hiso hinv hsurj hchar

end Langlands.HarishChandraSchwartz
