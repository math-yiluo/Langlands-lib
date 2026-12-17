import Langlands.Covering.KazhdanPatterson.KPSectionPlaceMoments
import Langlands.Covering.KazhdanPatterson.KPSectionAssemblyTrace
import Langlands.Global.AdeleQuotientCompactProof

/-! # Replacing the regular cells by the spherical test in a pair of traces -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped NNReal Classical Matrix.Norms.Operator
namespace Langlands.KazhdanPatterson.KPArchRadial
open Global Global.AdelicGroupPoints GroupScheme Global.RestrictionSplitCentre
open Automorphic Automorphic.GroupSchemeFunctions TraceFormula Analysis.OperatorIdeals
open Global.PositiveRealTorus HarmonicAnalysis Hecke ProductAssembly RealReductive
open _root_.MeasureTheory.Measure NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open DiscreteHeckeIsolation GeneralLinearGroupPoints CompletionPadic JacquetLanglands
open kpTraceCentreCoordinates
attribute [local instance] associatedSpectrumRationalGroup associatedSpectrumContinuousGroup
  associatedSpectrumSmoothGroup associatedSpectrumFormsGroup associatedSpectrumStableGroup
  associatedSpectrumOperatorGroup finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open NormalizedTwoCocycle.Extension (projection)
open GeneralLinear Filter
attribute [local instance] trivialCoefficientAction
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
open GeneralLinear GeneralLinear.BlockShape GeneralLinear.Iwasawa JacquetLanglands BaseChange Unramified
open NormalizedTwoCocycle.Extension (projection inl)
attribute [local instance] trivialCoefficientAction heckeFieldTopology heckeFieldValuativeRel
  heckeFieldLocalField LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open CharZeroLocalField Correspondence

private theorem liftHaar {Y Z : Type*} [Group Y] [TopologicalSpace Y] [IsTopologicalGroup Y]
    [LocallyCompactSpace Y] [T2Space Y] [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y]
    [Group Z] [TopologicalSpace Z] [IsTopologicalGroup Z] [LocallyCompactSpace Z] [T2Space Z]
    [SecondCountableTopology Z] [MeasurableSpace Z] [BorelSpace Z]
    (q : Y →* Z) (hp : IsProperMap q) (hs : Function.Surjective q) (δ : Measure Z)
    [IsHaarMeasure δ] [IsMulRightInvariant δ] :
    ∃ dM : Measure Y, IsHaarMeasure dM ∧ IsMulRightInvariant dM ∧ dM.map q = δ := by
  let m : Measure Y := Measure.haar
  have : IsHaarMeasure (m.map q) := isHaarMeasure_map m q hp.continuous hs
    (isProperMap_iff_tendsto_cocompact.mp hp).2
  let c := haarScalarFactor δ (m.map q)
  have hc : 0 < c := haarScalarFactor_pos_of_isHaarMeasure _ _
  have := IsHaarMeasure.nnreal_smul m hc.ne'
  have hk : IsCompact (q.ker : Set Y) := hp.isCompact_preimage (isCompact_singleton (x := (1 : Z)))
  refine ⟨c • m, this, isMulRightInvariant_of_openMap_compact_ker q hp.continuous
    (q.isOpenMap_of_sigmaCompact hs hp.continuous) hk _ δ,?_⟩
  rw [Measure.map_smul c hp.continuous.measurable.aemeasurable]
  exact (Measure.isMulLeftInvariant_eq_smul δ (m.map q)).symm

variable {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {r n : ℕ}
  [NeZero n] [Fintype (rootsOfUnity n E.Carrier)] {hn : (n : E.Carrier) ≠ 0}
  {κ : CentralTwoCocycle (GeneralLinear (r+1) E.Carrier) (rootsOfUnity n E.Carrier)}
  {H : E.Carrierˣ →* E.Carrierˣ →* rootsOfUnity n E.Carrier} {c : ℤ}
variable (D : LocalSplitData (projection (κ.pointwiseMul (determinantTwist (r := r+1) H c))))
  (hD : IsKPNormalizedIntegralSplitData (κ.pointwiseMul (determinantTwist H c)) D hn)
  {ε : FaithfulCoefficientCharacter (rootsOfUnity n E.Carrier)}
  (ϖ : E.Carrierˣ) (b : SphericalDominantExponents r)
variable {K : Type} [Field K] [NumberField K] {hζK : (primitiveRoots n K).Nonempty}
  {C : KPTraceCoverData hζK (r+1) c} {v : Global.FinitePlace K}
  (e : E.Carrier ≃+* (HeightOneSpectrum.adicAbv K v).Completion)
  (P : KPSectionPlaceEquiv e κ H c ε C)
variable [CharZero E.Carrier] [IsTotallyComplex K]
  [MeasurableSpace (GeneralLinear (r+1) ℂ)] [BorelSpace (GeneralLinear (r+1) ℂ)]
  (dm : Measure (GeneralLinear (r+1) ℂ)) [IsHaarMeasure dm]
  {w : Global.FinitePlace K} {y : RationalGL K (r+1)}
  (Q : KPSectionAuxiliaries C v w y)
local notation "L" => sectionPlaceLinear E ϖ b e
local notation "U" => sectionPlaceCover E D hD ϖ b e P
local notation "R" => kpSectionDetectionRadius n y
local notation "W" => KTheory.NumberFieldPlace K
local notation "Lin" => ∀ i : W, GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ
local notation "Cov" => ∀ i : W, (C.datum.localCocycle i).Extension → ℂ

/-- Simultaneous assembly for all regular combinations and the spherical pair,
at the odd indices of the archimedean power family. -/
def IsAssembledSectionFamily (f : SectionTestIndex r → ℕ → Lin)
    (u : SectionTestIndex r → ℕ → Cov) : Prop :=
  ∀ x k, Q.Assembled dm (L x) (U x) (2*k+1) (f x k) (u x k)

variable (he : Continuous e) (he' : Continuous e.symm) (hw : w ≠ v)
  {f : SectionTestIndex r → ℕ → ∀ i : KTheory.NumberFieldPlace K,
    GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ}
  {u : SectionTestIndex r → ℕ → ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ}

include he he' hw in
theorem IsAssembledSectionFamily.placed (h : IsAssembledSectionFamily E D hD ϖ b e P dm Q f u) :
    IsPlacedSectionFamily E D hD ϖ b e P dm R w f u := by
  let := C.topology
  have ht := sectionPlace_test E D hD ϖ b e P he he'
  obtain ⟨hl,hc⟩ := sectionPlace_levels E D hD ϖ b e P he he'
  refine ⟨?_,fun x => (h x 0).linear,fun x => (h x 0).cover,?_,hw⟩
  · refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
    · intro x k
      refine ⟨(h x k).arch,(h x k).factors (ht x).1,?_,?_⟩
      · intro i
        by_cases hi : i = v
        · subst i
          rw [(h x k).linear]
          exact (ht x).2.1
        rw [((h x k).away i hi).1]
        exact (Q.pair i).linear
      · intro i
        by_cases hi : i = v
        · subst i
          rw [(h x k).cover]
          exact (ht x).2.2
        rw [((h x k).away i hi).2]
        exact (Q.pair i).cover
    · intro x k i
      by_cases hi : i = v
      · subst i
        exact (h x k).linear.trans (h x 0).linear.symm
      exact ((h x k).away i hi).1.trans ((h x 0).away i hi).1.symm
    · intro x k i
      by_cases hi : i = v
      · subst i
        exact (h x k).cover.trans (h x 0).cover.symm
      exact ((h x k).away i hi).2.trans ((h x 0).away i hi).2.symm
    · exact fun i hi x => ((h x 0).away i hi).1.trans ((h none 0).away i hi).1.symm
    · exact fun i hi x => ((h x 0).away i hi).2.trans ((h none 0).away i hi).2.symm
    · filter_upwards [hl] with k hk x g
      rw [(h x 0).linear]
      exact hk x g
    · filter_upwards [hc] with k hk x g
      rw [(h x 0).cover]
      exact hk x g
  · rw [((h none 0).away w hw).1,((h none 0).away w hw).2]
    exact Q.cusp

local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "hr" => Nat.succ_ne_zero r
local notation "A" => C.datum
local notation "M" => (A).cocycle.Extension ⧸ kpSplitCentreLift A
local notation "Γ" => kpSplitCentreRationalSubgroup A C.rationalLift
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)
local notation "π" => kpSplitCentreQuotientProjection A hr
local notation "hσ" => WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζK c C.hc C.ρ
  C.hJ C.s C.hs C.hcoeff C.hTor
variable (hζ : (primitiveRoots n E.Carrier).Nonempty)
  (hn1 : LocalField.residueNormalizedAbsoluteValue E.Carrier (n : E.Carrier) = 1)
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hκ : ∀ s u : Fin (r+1) → E.Carrierˣ, κ (diagonalUnits s, diagonalUnits u) = torusPairing H 0 s u)
  (hnp : n.Coprime (residueChar E.Carrier))
  (hϖ : IsUniformizingElement (ValuativeRel.valuation E.Carrier) ϖ)
  (hgen : HasKPStandardGenerators E.Carrier r ϖ)
  (α : Measure ℝ≥0ˣ) [IsHaarMeasure α]

include he he' hζ hn1 hH hκ hnp hϖ hgen in
theorem IsPlacedSectionFamily.compare {R₀ : NumberField.InfinitePlace K → ℝ}
    (h : IsPlacedSectionFamily E D hD ϖ b e P dm R₀ w f u) (d : ℂ)
    (hc : ∀ a k z t, KPSectionOperatorTraces C α (f (some a) k) (u (some a) k) z t → z = d * t) :
    ∃ z t, KPSectionOperatorTraces C α (f none 0) (u none 0) z t ∧ z = d * t := by
  let := C.topology
  have := C.group
  let := (A).adelicTopology
  have := (A).adelic_isTopologicalGroup C.levels
  have := compactSpace_adeleQuotient K
  have := kpTraceNormOneRational_discrete K (r+1)
  have := kpSplitCentreRational_discreteTopology A C.rationalLift hσ C.levels C.proj hr
  obtain ⟨_,_,_,_,_,_,hg,hg',_,hl,_,_,_,ht,hm,hs⟩ := C.tensorTopology hr
  have hq := kpSplitCentreQuotientProjection_isOpenQuotientMap A C.levels C.proj hr
  have : SecondCountableTopology N := _root_.Topology.IsOpenQuotientMap.secondCountableTopology hq
  have : T2Space N := (normOneAdelicHomeomorph K (r+1)).symm.toHomeomorph.isEmbedding.t2Space
  let : MeasurableSpace M := borel _
  have : BorelSpace M := ⟨rfl⟩
  let : MeasurableSpace N := borel _
  have : BorelSpace N := ⟨rfl⟩
  obtain ⟨hδ,hδ'⟩ := kpTraceLinearUnitary.haar (K := K) (r := r)
  obtain ⟨dM,hμ,hμ',hmδ⟩ := liftHaar π (isProperMap_kpSplitCentreQuotientProjection A C.levels C.proj hr hA)
    hq.surjective δ
  have hf := h.linearMoments he he' α
  have hu := h.coverMoments he he' α dM
  obtain ⟨z,t,hz,ht,heq⟩ := HasLocalCharacterMoments.compare E κ H c D hD ε ϖ b
    hζ hn1 hH hκ hnp hϖ hgen hf hu d (fun a k z t hz ht => hc a k z t
      ⟨inferInstance,inferInstance,inferInstance,inferInstance,dM,hμ,hμ',δ,hδ,hδ',hmδ,hz,ht⟩)
  exact ⟨z,t,⟨inferInstance,inferInstance,inferInstance,inferInstance,dM,hμ,hμ',δ,hδ,hδ',hmδ,hz,ht⟩,heq⟩

include he he' hw hζ hn1 hH hκ hnp hϖ hgen in
/-- Comparison at all regular combinations implies comparison for an assembled
spherical pair, at the convolution square at infinity. -/
theorem sectionTraceReplacement (d : ℂ)
    (hc : ∀ a k f u z t, Q.Assembled dm (L (some a)) (U (some a)) (2*k+1) f u →
      KPSectionOperatorTraces C α f u z t → z = d * t) :
    ∃ f u z t, Q.Assembled dm (L none) (U none) 1 f u ∧
      KPSectionOperatorTraces C α f u z t ∧ z = d * t := by
  choose f u h using fun x k => Q.exists_assembled dm (L x) (U x) (2*k+1)
  have hp := IsAssembledSectionFamily.placed E D hD ϖ b e P dm Q he he' hw h
  obtain ⟨z,t,ht,heq⟩ := hp.compare E D hD ϖ b e P dm he he' hζ hn1 hH hκ hnp hϖ hgen α d
    (fun a k z t => hc a k _ _ z t (h (some a) k))
  exact ⟨f none 0,u none 0,z,t,h none 0,ht,heq⟩

end Langlands.KazhdanPatterson.KPArchRadial
