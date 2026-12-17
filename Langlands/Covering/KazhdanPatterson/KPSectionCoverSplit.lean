import Langlands.Covering.KazhdanPatterson.KPSectionCoverMoments
import Langlands.Covering.KazhdanPatterson.KPTraceTensorTraceClass
import Langlands.Covering.KazhdanPatterson.KPTraceCoverInsert

/-! # Quotient traces of cover sections after determinant splitting -/
noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2500000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
open scoped CategoryTheory.MonObj NNReal CompactlySupported
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.OperatorIdeals
open Filter MeasureTheory Topology Langlands.Global Langlands.GeneralLinear NumberField
open AlgebraicGeometry Langlands.GroupScheme
open Langlands.Covering.CentralCover Langlands.Covering.GenuineAutomorphic
open Langlands.QuotientIntegration Langlands.TraceFormula MeasureTheory.Measure Set
open Langlands.Analysis Langlands.Hecke
open IsDedekindDomain GlobalClassFieldTheory.Reciprocity CoverStandardRadicalLifts
namespace Langlands.KazhdanPatterson.KPArchRadial
open NormalizedTwoCocycle.Extension (projection)
open AdelicGroupPoints HarmonicAnalysis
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
private local instance : MeasurableSpace ℝ≥0ˣ := borel _
private local instance : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
local notation "cov" => isFiniteCentralCovering_kpCoverProjection D hOpen hπ
local notation "E" => D.cocycle.Extension
local notation "M" => D.cocycle.Extension ⧸ kpSplitCentreLift D
local notation "Γ" => kpSplitCentreRationalSubgroup D σ
private local instance : TopologicalSpace D.cocycle.Extension := D.adelicTopology
private local instance : MeasurableSpace E := borel _
private local instance : BorelSpace E := ⟨rfl⟩

/-- A smooth section value with a smooth convolution presentation whose
right factor has zero translated radical integrals for all standard lifts. -/
def IsCoverSectionProduct (k : E → ℂ) : Prop :=
  letI := D.adelic_isTopologicalGroup hOpen
  IsCoverTestFunction (kpCoverProjection D) k ∧
  ∃ (c : ℂ) (f g : E → ℂ), IsCoverTestFunction (kpCoverProjection D) f ∧
    IsCoverTestFunction (kpCoverProjection D) g ∧
    (∀ (P : StandardParabolicFamily K (kpLinearScheme K r))
      (j : CoverStandardRadicalLifts P (kpCoverProjection D) (kpCoverRationalLift D σ)),
      j.HasZeroRadicalIntegrals g) ∧ k = c • convolutionIntegral (coverHaarMeasure cov) f g

section Tensor
variable {v : Global.FinitePlace K} {B : Type*} [CommGroup B]
  {τ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) B}
  [TopologicalSpace τ.Extension] [MeasurableSpace τ.Extension]
  (e : (D.localCocycle (.inl v)).Extension ≃* τ.Extension)
  [IsTopologicalGroup τ.Extension] [BorelSpace τ.Extension]
  [∀ i, MeasurableSpace (D.localCocycle i).Extension]
  [∀ i, BorelSpace (D.localCocycle i).Extension]
local notation "V" => KTheory.NumberFieldPlace K
local notation "Y" => fun w => NormalizedTwoCocycle.Extension (D.localCocycle w)

theorem isCoverSectionProduct_of_tensor (m : ∀ i : V, Measure (Y i)) [∀ i, (m i).IsHaarMeasure]
    [∀ i, SigmaFinite (m i)] [∀ i, (m i).IsInvInvariant]
    {ε : A →* ℂˣ} {t : ∀ i : V, Y i → ℂ} (ht : kpTraceSupercuspTensor D e m ε t)
    (hs : kpTraceSmoothFactors D t) (he : IsHomeomorph e) (heq : ∀ a, projection τ (e a) = a.right) :
    IsCoverSectionProduct D hOpen hπ σ (D.restrictedTensor t) := by
  have := D.adelic_isTopologicalGroup hOpen
  have := (cov).t2Space
  have := (cov).locallyCompactSpace
  have := (cov).secondCountableTopology
  have := isHaarMeasure_coverHaarMeasure cov
  have := adelicHaarUnimodularity.2 K (kpLinearScheme K r) (isConnectedReductive_generalLinear K (Fin r))
  have := isMulRightInvariant_of_openMap_compact_ker (kpCoverProjection D)
    (cov).isCoveringMap.continuous (cov).isCoveringMap.isOpenMap (cov).finite_ker.isCompact
    (coverHaarMeasure cov) Measure.haar
  obtain ⟨f,g,h,u,b,w,hu,hb,ht,hc,hU,hB,hw,hw'⟩ := ht
  obtain ⟨a,ha⟩ := hu.coverConvolution D hOpen hπ (coverHaarMeasure cov) m hb ht hc
  have hfac := hb.hasCoverFactor D v
  rw [hw] at hfac
  exact ⟨ht.coverTest D hOpen hπ hs,a,_,_,hU,hB,
    fun _ j => hfac.hasZeroRadicalIntegrals D e hOpen hπ he heq hw' j hB,ha⟩
end Tensor

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
  (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1) (hne : ν ≠ 0) [IsFiniteMeasure ν]
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpSplitCentreQuotientAction D ν hν
local notation "d" => kpTraceCoverSplit D hOpen hπ hr hA

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

omit [Finite A] in
include hOpen hne in
private theorem quotientTrace [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
    [DiscreteTopology Γ] [MeasurableSpace M] [BorelSpace M] (dm : Measure M)
    [IsHaarMeasure dm] [IsMulRightInvariant dm] {k : M → ℂ} {S : H →L[ℂ] H}
    (hS : ∀ x, S x = ∫ g, k g • R g x ∂dm) (ht : IsTraceClass S) :
    letI := D.adelic_isTopologicalGroup hOpen
    kpTraceOperatorTrace Γ dm k (operatorTrace S) := by
  have := D.adelic_isTopologicalGroup hOpen
  obtain ⟨ρ,hρ,U,hU⟩ := exists_kpSplitCentreQuotient_intertwiner D σ hOpen ν hν hne dm
  refine ⟨ρ,hρ,isometryConj U.symm S,?_,isTraceClass_isometryConj U.symm S ht,
    operatorTrace_isometryConj U.symm S ht⟩
  intro x
  change U.symm (S (U x)) = _
  rw [hS]
  refine (U.symm.toLinearIsometry.integral_comp_comm _).symm.trans ?_
  apply integral_congr_ae
  filter_upwards with g
  change U.symm (k g • R g (U x)) = _
  rw [map_smul,← hU,U.symm_apply_apply]

include hσ hne in
/-- The integral normalization in split coordinates is common to every
section value, independently of the power and the varying local input. -/
theorem coverSectionTrace (α : Measure ℝ≥0ˣ) [IsHaarMeasure α] (b : ℂ)
    [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M] [DiscreteTopology Γ]
    [MeasurableSpace M] [BorelSpace M] (dm : Measure M) [IsHaarMeasure dm] [IsMulRightInvariant dm]
    {L : Type} [TopologicalSpace L] {X : Type*}
    (k : ℕ → SchwartzBruhat L → E → ℂ) (f : X → SchwartzBruhat L)
    (ht : ∀ x i, IsCoverSectionProduct D hOpen hπ σ (k i (f x))) :
    letI := D.adelic_isTopologicalGroup hOpen
    ∃ z, HasCoverSectionTrace D hOpen hπ σ hν k f Γ dm z
      (fun x i => kpTraceNormalizedSplit d α b (k i (f x))) := by
  have := D.adelic_isTopologicalGroup hOpen
  have := (cov).t2Space
  have := (cov).locallyCompactSpace
  have := (cov).secondCountableTopology
  have := isHaarMeasure_coverHaarMeasure cov
  have : SecondCountableTopology ℝ≥0ˣ := Units.isEmbedding_val₀.secondCountableTopology
  have hnorm : ∀ y x, ‖kpL2BoundedAction hν y x‖ = ‖x‖ := fun y => (kpL2RightTranslate ν hν y).norm_map
  have hcont := continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA
  have hR (x : H) : Continuous fun m => R m x :=
    (QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)).continuous_iff.mpr (hcont x)
  obtain ⟨P,j,hj⟩ := exists_kpTraceCoverProduct_traceClass D hOpen hπ σ hσ hν hr hA hne
  have := (d).symm.isHaarMeasure_map (α.prod dm)
  let c := Measure.haarScalarFactor ((α.prod dm).map (d).symm) (coverHaarMeasure cov)
  let z : ℂ := b⁻¹ * ((c : ℝ) : ℂ)
  refine ⟨z,fun x i => ?_⟩
  let t := k i (f x)
  obtain ⟨hk,a,p,g,hp,hg,hz,he⟩ := ht x i
  let S := integratedIsometricAction (coverHaarMeasure cov) (kpL2BoundedAction hν) hnorm
    (fun w => (hcont w).aestronglyMeasurable) t (hk.1.1.integrable_of_hasCompactSupport hk.2.1)
  have hS : IsTraceClass S := by
    apply hj t _ S (fun _ => rfl)
    unfold t
    rw [he]
    exact Submodule.smul_mem _ a (Submodule.subset_span ⟨_,_,hp,hg,hz P j,rfl⟩)
  have hT := isTraceClass_smul z S hS
  refine ⟨hk,?_,z • S,fun _ => rfl,hT,quotientTrace D hOpen σ hν hne dm ?_ hT⟩
  · intro Q l J hJ dn hdn y w
    have hzero := (hz Q l).convolution cov hp hg J hJ dn hdn y w
    rw [he]
    simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,hzero,mul_zero]
  · intro w
    have ha (m : M) : kpTraceNormalizedSplit d α b t m = b⁻¹ * kpTraceSplitAverage d α t m :=
      integral_const_mul _ _
    change (z • S) w = ∫ m, kpTraceNormalizedSplit d α b t m • R m w ∂dm
    simp_rw [ha,mul_smul]
    rw [integral_smul,_root_.smul_apply,show z = b⁻¹ * ((c : ℝ) : ℂ) from rfl,mul_smul,
      kpTraceSplitAverage_integral d (coverHaarMeasure cov) α dm t hk.1.1 hk.2.1 _ (hR w),
      NNReal.smul_def,Complex.coe_smul]
    congr 2
    change (∫ y, t y • kpL2RightAction ν hν y w ∂coverHaarMeasure cov) = _
    apply integral_congr_ae
    filter_upwards with y
    rw [kpTraceCoverSplit_apply]
    rfl

end Langlands.KazhdanPatterson.KPArchRadial
