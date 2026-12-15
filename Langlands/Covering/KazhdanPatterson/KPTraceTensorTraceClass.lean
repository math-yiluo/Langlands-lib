import Langlands.Covering.KazhdanPatterson.KPTraceTensorConvolution
import Langlands.Covering.KazhdanPatterson.KPTraceCoverProjection

/-! # Trace class from local convolution and a supercuspidal factor -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u
open scoped CategoryTheory.MonObj NNReal CompactlySupported
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity CoverStandardRadicalLifts
open scoped Classical

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective inl)
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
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

open AdelicBlockDeterminantCharacter AdelicGroupPoints
private local instance splitMeasurable : MeasurableSpace ℝ≥0ˣ := borel _
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D σ

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpSplitCentreQuotientAction D ν hν

variable {v : Global.FinitePlace K} {B : Type u} [CommGroup B]
  {τ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) B}
  [TopologicalSpace τ.Extension] [MeasurableSpace τ.Extension]
  (e : (D.localCocycle (.inl v)).Extension ≃* τ.Extension)
  [IsTopologicalGroup τ.Extension] [BorelSpace τ.Extension]

local notation "V" => KTheory.NumberFieldPlace K
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "Y" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)
variable [∀ i, MeasurableSpace (D.localCocycle i).Extension]
  [∀ i, BorelSpace (D.localCocycle i).Extension]

/-- Local convolution data with smooth adelic lifts of the two inputs
and a supercuspidal factor on the right at `v`. -/
def kpTraceSupercuspTensor (m : ∀ i : V, Measure (Y i)) (ε : A →* ℂˣ)
    (t : ∀ i : V, Y i → ℂ) : Prop :=
  letI := D.adelicTopology
  ∃ (f g h : ∀ i : V, (L) i → ℂ) (u b : ∀ i : V, Y i → ℂ) (w : τ.Extension → ℂ),
    kpTraceTensorFactors D ε f u ∧ kpTraceTensorFactors D ε g b ∧ kpTraceTensorFactors D ε h t ∧
    kpTraceLocalConvolution m u b t ∧ IsCoverTestFunction (kpCoverProjection D) (D.restrictedTensor u) ∧
    IsCoverTestFunction (kpCoverProjection D) (D.restrictedTensor b) ∧
    b (.inl v) = w ∘ e ∧ IsCoverSupercuspForm τ w

include hOpen hπ hσ hν in
theorem kpTraceSupercuspTensor.traceClass (m : ∀ i : V, Measure (Y i)) [∀ i, (m i).IsHaarMeasure]
    [∀ i, SigmaFinite (m i)] [∀ i, (m i).IsInvInvariant]
    {ε : A →* ℂˣ} {t : ∀ i : V, Y i → ℂ} (ht : kpTraceSupercuspTensor D e m ε t)
    (he : IsHomeomorph e) (heq : ∀ a, projection τ (e a) = a.right)
    (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) (hne : ν ≠ 0) [IsFiniteMeasure ν]
    (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] [α.IsMulRightInvariant] (c : ℂ) :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [DiscreteTopology Γ] [MeasurableSpace M] [BorelSpace M]
      (dm : Measure M) [dm.IsHaarMeasure] [dm.IsMulRightInvariant] (s : KPTraceCentralTest Γ)
      (T : H →L[ℂ] H), s.RealizesCut dm R T →
      s.f = kpTraceAdelicCoverTest D hOpen hπ hr hA α c t → IsTraceClass T ∧
        (∀ x, T x ∈ discretePart (kpL2RightAction ν hν)) ∧ kpTraceOperatorTrace Γ dm s.cut (operatorTrace T) := by
  letI := D.adelicTopology
  letI := D.adelic_isTopologicalGroup hOpen
  letI : MeasurableSpace E := borel E
  letI : BorelSpace E := ⟨rfl⟩
  letI := (cov).t2Space
  letI := (cov).locallyCompactSpace
  letI := (cov).secondCountableTopology
  letI := isHaarMeasure_coverHaarMeasure cov
  letI := adelicHaarUnimodularity.2 K (kpLinearScheme K r) (isConnectedReductive_generalLinear K (Fin r))
  letI := isMulRightInvariant_of_openMap_compact_ker (kpCoverProjection D)
    (cov).isCoveringMap.continuous (cov).isCoveringMap.isOpenMap (cov).finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar
  intro _ _ _ _ _ _ dm _ _ s T hT hs
  obtain ⟨f,g,h,u,b,w,hu,hb,ht,hc,hU,hB,hw,hw'⟩ := ht
  obtain ⟨a,ha⟩ := hu.coverConvolution D hOpen hπ (coverHaarMeasure cov) m hb ht hc
  have hfac := hb.hasCoverFactor D v
  rw [hw] at hfac
  refine kpTraceIsSplitAverage.supercuspProduct D hOpen hπ σ hσ hν e he heq hr hA hne α dm s T hT
    (c⁻¹ • D.restrictedTensor t) ?_ ?_
  · rw [ha]
    apply Submodule.smul_mem
    apply Submodule.smul_mem
    exact Submodule.subset_span ⟨_,_,w,hU,hB,hfac,hw',rfl⟩
  · rw [hs]
    exact kpTraceCoverSplit_average D hOpen hπ hr hA α c (D.restrictedTensor t)

end Langlands.KazhdanPatterson
