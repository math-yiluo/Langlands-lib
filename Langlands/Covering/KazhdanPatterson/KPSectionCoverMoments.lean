import Langlands.Covering.KazhdanPatterson.KPSectionCoverFiber
import Langlands.Covering.KazhdanPatterson.KPSectionCoverSpace
import Langlands.Covering.KazhdanPatterson.KPGenuineLevelSmoothing
import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter
import Langlands.Covering.KazhdanPatterson.KPDiscreteFiniteComponentProof
import Langlands.Covering.KazhdanPatterson.KPDiscreteTestProduct
import Langlands.TraceFormula.SplitOrbitalMatching
import Langlands.Group.GL.LeviCentralQuotientMeasure

/-! # Cover moments on the discrete part of a common smoothing space -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false
open scoped NNReal CompactlySupported
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke

namespace Langlands.KazhdanPatterson.KPArchRadial
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

open HarmonicAnalysis RealReductive ProductAssembly AdelicGroupPoints
open _root_.MeasureTheory.Measure

/-- Unimodularity of the assembled group gives inversion invariance of the
Haar measures on both factors. -/
theorem ProductAssembly.invInvariant {G B E : Type*} [Group G] [Group B] [Group E]
    [TopologicalSpace G] [TopologicalSpace B] [TopologicalSpace E] (q : ProductAssembly G B E)
    [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    [LocallyCompactSpace G] [T2Space G] [IsTopologicalGroup B] [MeasurableSpace B] [BorelSpace B]
    [SecondCountableTopology B] [LocallyCompactSpace B] [T2Space B] [IsTopologicalGroup E]
    [MeasurableSpace E] [BorelSpace E] [T2Space E] [SecondCountableTopology E] [LocallyCompactSpace E]
    (dm : Measure G) (ν : Measure B) (η : Measure E) [IsHaarMeasure dm] [IsHaarMeasure ν]
    [IsHaarMeasure η] [IsMulRightInvariant η] : IsInvInvariant dm ∧ IsInvInvariant ν := by
  have hk : IsCompact (q.hom.ker : Set (G × B)) := q.proper.isCompact_preimage
    (isCompact_singleton (x := (1 : E)))
  have := isMulRightInvariant_of_openMap_compact_ker q.hom q.proper.continuous
    (q.hom.isOpenMap_of_sigmaCompact q.onto q.proper.continuous) hk (dm.prod ν) η
  obtain ⟨U,hU,hu⟩ := exists_compact_mem_nhds (1 : G)
  obtain ⟨V,hV,hv⟩ := exists_compact_mem_nhds (1 : B)
  have := isMulRightInvariant_fst_of_prod dm ν V hV.isClosed.measurableSet
    (ν.measure_pos_of_mem_nhds hv).ne' hV.measure_lt_top.ne
  have := isMulRightInvariant_snd_of_prod dm ν U hU.isClosed.measurableSet
    (dm.measure_pos_of_mem_nhds hu).ne' hU.measure_lt_top.ne
  have := TraceFormula.regular_of_isHaarMeasure dm
  have := TraceFormula.regular_of_isHaarMeasure ν
  exact ⟨Langlands.isInvInvariant_of_isMulRightInvariant dm,Langlands.isInvInvariant_of_isMulRightInvariant ν⟩

section Cover
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A] [Finite A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ g, kpNumberFieldAdelicProjection D (σ g) = AdelicGL.rational K r g)

private local instance kpLinearScheme_locallyOfFiniteType :
    LocallyOfFiniteType (kpLinearScheme K r).X.hom :=
  have := (isConnectedReductive_generalLinear K (Fin r)).smooth
  inferInstance
local notation "E" => D.cocycle.Extension
local notation "T" => kpPureArchimedeanSubgroup D
local notation "B" => kpFiniteAdelicCover D
local notation "q" => coverAssembly D hOpen hπ
variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "H" => Lp ℂ 2 ν
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ
open scoped CategoryTheory.MonObj in
set_option linter.style.haveILetI false in
private theorem coverHaar_right :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    IsMulRightInvariant (coverHaarMeasure cov) := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := (cov).t2Space
  letI := (cov).locallyCompactSpace
  letI := (cov).secondCountableTopology
  letI := isHaarMeasure_coverHaarMeasure cov
  letI := adelicHaarUnimodularity.2 K (kpLinearScheme K r) (isConnectedReductive_generalLinear K (Fin r))
  exact isMulRightInvariant_of_openMap_compact_ker (kpCoverProjection D)
    (cov).isCoveringMap.continuous (cov).isCoveringMap.isOpenMap (cov).finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar

local notation "R" => kpL2BoundedAction hν
local notation "I" => kpTraceCoverIntegral D hOpen hπ σ hν
variable {L : Type} [Group L] [TopologicalSpace L] {X : Type*}
  (k : ℕ → SchwartzBruhat L → D.cocycle.Extension → ℂ) (f : X → SchwartzBruhat L)
  {N : Type*} [Group N] [TopologicalSpace N] [IsTopologicalGroup N] [T2Space N]
  [LocallyCompactSpace N] [SecondCountableTopology N] [MeasurableSpace N] [BorelSpace N]
  (Δ : Subgroup N) [DiscreteTopology Δ] (δ : Measure N) [IsHaarMeasure δ] [IsMulRightInvariant δ]
  (z : ℂ) (u : X → ℕ → N → ℂ)

/-- The selected smooth tests have vanishing translated radical integrals,
and their normalized operators have the prescribed quotient traces. -/
def HasCoverSectionTrace (k : ℕ → SchwartzBruhat L → E → ℂ) (f : X → SchwartzBruhat L)
    (Δ : Subgroup N) [DiscreteTopology Δ] (δ : Measure N) [IsHaarMeasure δ] [IsMulRightInvariant δ]
    (z : ℂ) (u : X → ℕ → N → ℂ) : Prop :=
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  ∀ (x : X) (i : ℕ), IsCoverTestFunction (kpCoverProjection D) (k i (f x)) ∧
    (∀ (P : StandardParabolicFamily K (kpLinearScheme K r))
      (j : CoverStandardRadicalLifts P (kpCoverProjection D) (kpCoverRationalLift D σ)),
      j.HasZeroRadicalIntegrals (k i (f x))) ∧
    ∃ S : H →L[ℂ] H, (∀ w, S w = z • I (k i (f x)) w) ∧ IsTraceClass S ∧
      kpTraceOperatorTrace Δ δ (u x i) (operatorTrace S)

variable [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L] [TotallyDisconnectedSpace L]
  [SecondCountableTopology L] [MeasurableSpace L] [BorelSpace L] (m : Measure L)
  [IsHaarMeasure m] [IsInvInvariant m] {J : Type*} [Fintype J] (j : L →* D.cocycle.Extension)
  {D hOpen hπ σ k f Δ δ z u}

set_option linter.style.haveILetI false in
include hσ in
theorem coverSectionMoments (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν]
    (ht : HasCoverSectionTrace D hOpen hπ σ hν k f Δ δ z u)
    (hsep : ∀ (W : Submodule ℂ H), ∀ hw : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) W,
      HasSectionModel R j W hw.2.2.1) (F : ℕ → T → ℂ) (hs : HasPureSlices D (F 0)) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    (∀ [MeasurableSpace T] [BorelSpace T] (dm : Measure T) [IsHaarMeasure dm],
      ∃ c, IsScaledPowerFamily dm F c) →
    Continuous j → (∀ i, IsSectionExtension J j (k i)) →
    (q).HasSectionProducts (F := F) k f →
    ∃ (V : Submodule ℂ H) (_ : CompleteSpace V) (S : Set (Submodule ℂ H)) (P : S → X → ℂ),
      (∀ i, IsSectionCharacter m f (P i)) ∧ HasOperatorMoments V Δ δ P u := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI : BorelSpace (KPAutomorphicQuotient D σ) := ⟨rfl⟩
  letI := (cov).t2Space
  letI := (cov).locallyCompactSpace
  letI := (cov).secondCountableTopology
  letI := isHaarMeasure_coverHaarMeasure cov
  letI := coverHaar_right D hOpen hπ
  have hT := kpPureArchimedeanCover K n r A D hOpen hπ
  have : LocallyCompactSpace (InfiniteAdelicGL K r) := (infiniteAdelicGLRealReductive K r).locallyCompactSpace
  have : LocallyCompactSpace T := hT.1.locallyCompactSpace
  have : T2Space T := hT.2.1
  have : SecondCountableTopology T := hT.2.2.1
  have := finiteAdelicGL_nonarchimedeanGroup K r
  have : LocallyCompactSpace B := (finiteProjection_cover D hOpen hπ).locallyCompactSpace
  have : SecondCountableTopology B := TopologicalSpace.Subtype.secondCountableTopology (B : Set E)
  let : MeasurableSpace T := borel _
  have : BorelSpace T := ⟨rfl⟩
  let : MeasurableSpace B := borel _
  have : BorelSpace B := ⟨rfl⟩
  let dm := (Measure.haar : Measure T)
  let β := (Measure.haar : Measure B)
  have : IsHaarMeasure dm := by unfold dm; infer_instance
  have : IsHaarMeasure β := by unfold β; infer_instance
  obtain ⟨hdm,hβ⟩ := (q).invInvariant dm β (coverHaarMeasure cov)
  intro hF hj he hp
  obtain ⟨c,hc⟩ := hF dm
  obtain ⟨M,hM⟩ := exists_coverSmoothing D hOpen hπ σ hσ hν hr hA hne
  have hn : ∀ y x, ‖R y x‖ = ‖x‖ := fun y => (kpL2RightTranslate ν hν y).norm_map
  have hcont : ∀ x, Continuous fun y => R y x := continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA
  refine discreteSectionMoments (η := coverHaarMeasure cov) (ρ := R) (ν := β) (u := u)
    (Δ := Δ) (δ := δ) (z := z) hn hcont hc m hp M hM.1 hM.2.1 ?_ ?_ hj he (fun W _ => hsep W)
  · intro V _ hV hv
    have := coverAssembly_finite_ker D hOpen hπ
    let := Fintype.ofFinite (q).hom.ker
    apply (q).levelSmoothing_of_fiberSum dm β (coverHaarMeasure cov) R hn hcont hc V hv
    intro U hU S hS
    refine hM.2.2.2 V hV ((q).fiberSum (F 0) (HeckeAlgebra.normalizedIndicator β U hU)) ?_ S hS
    let g := HeckeAlgebra.toTestFunction β (HeckeAlgebra.normalizedIndicator β U hU)
    apply coverFiber_test D hOpen hπ (g := HeckeAlgebra.normalizedIndicator β U hU)
      hs hc.2.1 hc.2.2.1 g.locallyConstant.continuous g.hasCompactSupport
    filter_upwards [U.isOpen.mem_nhds U.one_mem] with b hb t
    exact (HeckeAlgebra.normalizedIndicator_mem_biInvariant β U hU).2 ⟨b,hb⟩ t
  · intro x i
    obtain ⟨hu,hz,S,hS,hcS,htS⟩ := ht x i
    refine ⟨S,hS,hcS,?_,htS⟩
    intro w
    rw [hS]
    exact M.smul_mem z (hM.2.2.1 _ hu hz w)
end Cover

open IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

/-- Finite-place models on all the irreducible summands used in the cover moments. -/
theorem coverSectionModel {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
    {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ} (C : KPTraceCoverData hζ (r' + 1) c)
    (v : HeightOneSpectrum (𝓞 K))
    (Dv : LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := C.topology
    letI := Dv.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant _ _ ν) [IsFiniteMeasure ν] (W : Submodule ℂ (Lp ℂ 2 ν)),
    ∀ hw : IsIrreducibleSubrepresentation (kpL2RightAction ν hν) W,
      HasSectionModel (kpL2BoundedAction hν)
        (kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs) W hw.2.2.1 := by
  let := C.topology
  have := C.group
  let := Dv.topology
  intro ν hν hfin W hw
  have : CompleteSpace W := hw.1.completeSpace_coe
  obtain ⟨U,hU,hU',π,ha,hi,hir⟩ := kpDiscreteFiniteComponent K n hζ r' c C.hc C.ρ C.J
    C.hJ C.s C.hs C.hcoeff C.hTor C.levels C.proj ν hν hfin v Dv (C.isHomeomorph_twisted v Dv) W hw
  exact ⟨U,hU,hU',π,ha,hir,IsKPL2RightTranslationIsotypic.occurrencesSeparate hν hw.2.2.1 hi⟩

end Langlands.KazhdanPatterson.KPArchRadial
