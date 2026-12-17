import Langlands.Covering.KazhdanPatterson.KPSectionCharacterComparison
import Langlands.Covering.KazhdanPatterson.KPSectionAuxiliaryPair
import Langlands.Covering.KazhdanPatterson.KPTraceCoverMeasure

/-! # Local character moments for the distinguished place -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal Classical Matrix.Norms.Operator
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
  (R : NumberField.InfinitePlace K → ℝ) (w : Global.FinitePlace K)
  (f : SectionTestIndex r → ℕ → ∀ i : KTheory.NumberFieldPlace K,
    GeneralLinear (r+1) (KTheory.placeCompletion K i) → ℂ)
  (u : SectionTestIndex r → ℕ → ∀ i : KTheory.NumberFieldPlace K, (C.datum.localCocycle i).Extension → ℂ)

/-- A power family at the transported tests, with a second supercuspidal place. -/
structure IsPlacedSectionFamily : Prop where
  powers : IsPowerSectionFamily C dm R v none f u
  linear : ∀ x, f x 0 (.inl v) = sectionPlaceLinear E ϖ b e x
  cover : ∀ x, u x 0 (.inl v) = sectionPlaceCover E D hD ϖ b e P x
  aux : KPSectionAuxiliaryPair C w (f none 0 (.inl w)) (u none 0 (.inl w))
  distinct : w ≠ v

namespace IsPlacedSectionFamily
variable {E D hD ϖ b e P dm R w f u}
  (h : IsPlacedSectionFamily E D hD ϖ b e P dm R w f u)
  (he : Continuous e) (he' : Continuous e.symm) (α : Measure ℝ≥0ˣ) [IsHaarMeasure α]
include h he he'
local notation "Fv" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "Gv" => GeneralLinear (r+1) Fv
local notation "T" => kpFinitePlaceTwistedCocycle hζK v c C.hc C.ρ
local notation "l" => sectionLinearFamily E ϖ b
local notation "t" => sectionCoverFamily E κ H c D hD ε ϖ b
local notation "GLG" => GroupScheme.GeneralLinear.groupScheme (Fin (r+1)) (CommRingCat.of K)
local notation "N" => AdelicGL.determinantNormOne K (r+1)
local notation "Δ" => adelicDeterminantNormOneRational K (r+1)
local notation "δ" => Measure.map (normOneAdelicHomeomorph K (r+1))
  (Measure.haar : Measure (normOneSubgroup K GLG))
local notation "hr" => Nat.succ_ne_zero r

private local instance : T2Space Gv := LocalFieldTopology.generalLinear_t2Space _ _
private local instance : LocallyCompactSpace Gv := LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance : TotallyDisconnectedSpace Gv := LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
private local instance : SecondCountableTopology Gv := LocalFieldTopology.generalLinear_secondCountableTopology _ _

omit [CharZero E.Carrier] in
theorem linearMoments [CompactSpace (AdeleQuotient K)]
    [T2Space N] [LocallyCompactSpace N] [SecondCountableTopology N]
    [MeasurableSpace N] [BorelSpace N] [DiscreteTopology Δ]
    [(δ).IsHaarMeasure] [(δ).IsMulRightInvariant] :
    HasLocalCharacterMoments (l) Δ δ (fun x i => kpTraceAdelicLinearTest hr n α 1 (f x i)) := by
  let : MeasurableSpace Gv := borel _
  have : BorelSpace Gv := ⟨rfl⟩
  let m : Measure Gv := Measure.haar
  have := TraceFormula.regular_of_isHaarMeasure m
  have := kpTrace_linear_rightHaar m
  have := Langlands.isInvInvariant_of_isMulRightInvariant m
  let j := BaseChange.generalLinearRingEquiv (n := r+1) e he he'
  apply HasCharacterMoments.pullback (m := m) j
  exact h.powers.linearMoments h.distinct α 1 m (sectionTransport j (l))
    (fun x => (h.linear x).trans (sectionPlaceLinear_eq E ϖ b e he he' x)) h.aux.linear_cusp

local notation "A" => C.datum
local notation "B" => (T).Extension
local notation "M" => (A).cocycle.Extension ⧸ kpSplitCentreLift A
local notation "Γ" => kpSplitCentreRationalSubgroup A C.rationalLift
local notation "hA" => fun a : rootsOfUnity n K => (show a ^ n = 1 from Subtype.ext a.property)

theorem coverMoments :
    letI := C.topology
    letI := C.group
    letI := (A).adelicTopology
    letI := (A).adelic_isTopologicalGroup C.levels
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := D.t2Space
    letI := D.locallyCompactSpace
    letI := D.totallyDisconnectedSpace
    ∀ [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [DiscreteTopology Γ]
      [MeasurableSpace M] [BorelSpace M] (dM : Measure M) [IsHaarMeasure dM] [IsMulRightInvariant dM],
    HasLocalCharacterMoments (t) Γ dM
      (fun x i => kpTraceAdelicCoverTest A C.levels C.proj hr hA α 1 (u x i)) := by
  let := C.topology
  have := C.group
  let := (A).adelicTopology
  have := (A).adelic_isTopologicalGroup C.levels
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  intro _ _ _ _ _ _ dM _ _
  obtain ⟨ν,hν,hn,hfin⟩ := kpTraceCoverMeasure C (Nat.succ_pos r)
  obtain ⟨S⟩ := C.exists_twistedSplitting v
  let := S.topology
  have := S.isTopologicalGroup
  have : T2Space B := S.t2Space
  have : LocallyCompactSpace B := S.locallyCompactSpace
  have : TotallyDisconnectedSpace B := S.totallyDisconnectedSpace
  have : SecondCountableTopology ((A).localCocycle (.inl v)).Extension :=
    (C.tensorTopology hr).2.2.2.2.1 _
  have : SecondCountableTopology B :=
    (C.traceLocalHomeomorph v S).symm.toHomeomorph.isEmbedding.secondCountableTopology
  let : MeasurableSpace Gv := borel _
  have : BorelSpace Gv := ⟨rfl⟩
  let : MeasurableSpace B := borel _
  have : BorelSpace B := ⟨rfl⟩
  let m : Measure B := Measure.haar
  have := kpTrace_linear_rightHaar (Measure.haar : Measure Gv)
  have hk : IsCompact ((projection T).ker : Set B) := by
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection]
    exact (Set.finite_range _).isCompact
  have := isMulRightInvariant_of_openMap_compact_ker (projection T) S.continuous_projection
    S.isOpenMap_projection hk m Measure.haar
  have := Langlands.isInvInvariant_of_isMulRightInvariant m
  let j := P.continuousEquiv he he' D S
  apply HasCharacterMoments.pullback (m := m) j
  exact h.powers.coverMoments h.distinct α 1 h.aux.cover_cusp S hν hn dM m (sectionTransport j (t))
    (fun x => (h.cover x).trans (sectionPlaceCover_eq E D hD ϖ b e P he he' S x))

end IsPlacedSectionFamily
end Langlands.KazhdanPatterson.KPArchRadial
