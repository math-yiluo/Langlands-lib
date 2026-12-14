import Langlands.Covering.KazhdanPatterson.KPTraceSplitIntegral
import Langlands.Covering.KazhdanPatterson.KPTraceSupercuspFactor
import Langlands.Covering.KazhdanPatterson.KPTraceDiscreteRange
import Langlands.Covering.KazhdanPatterson.KPDiscreteCentralCharacter

/-! # Trace class and discrete image for central tests on the split quotient -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
universe u v w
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
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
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
local notation "q" => QuotientGroup.mk' (kpSplitCentreLift D)
local notation "Γ" => kpSplitCentreRationalSubgroup D σ

/-- The quotient test is the integral over the lifted split scalars,
parametrized by determinant norm. -/
def kpTraceIsSplitAverage (α : Measure ℝ≥0ˣ) (k : E → ℂ) (f : M → ℂ) : Prop :=
  ∃ j : ℝ≥0ˣ →* E, (∀ t, determinantNorm K r (kpNumberFieldAdelicProjection D (j t)) = t) ∧
    kpSplitCentreLift D = j.range ∧ ∀ g, f (q g) = ∫ t, k (j t * g) ∂α

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)
local notation "H" => Lp ℂ 2 ν
local notation "R" => kpSplitCentreQuotientAction D ν hν

include hOpen hπ hσ hν in
theorem kpTraceIsSplitAverage.traceClass (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    [IsFiniteMeasure ν] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    ∀ [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [DiscreteTopology Γ] [MeasurableSpace M] [BorelSpace M]
      («μ» : Measure M) [«μ».IsHaarMeasure] [«μ».IsMulRightInvariant] (s : KPTraceCentralTest Γ)
      (T : H →L[ℂ] H), s.RealizesCut «μ» R T →
      ∀ k : E → ℂ, Continuous k → HasCompactSupport k → kpTraceIsSplitAverage D α k s.f →
      (∀ B : H →L[ℂ] H, (∀ x, B x = kpTraceCoverIntegral D hOpen hπ σ hν k x) →
        IsTraceClass B) → IsTraceClass T := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let := (cov).t2Space
  let := (cov).locallyCompactSpace
  let := (cov).secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure cov
  intro _ _ _ _ _ _ «μ» _ _ s T hT k hk hK hf ht
  obtain ⟨j,hj,hker,havg⟩ := hf
  let δ := (determinantNorm K r).toMonoidHom.comp (kpNumberFieldAdelicProjection D)
  have hc : Continuous δ := (determinantNorm K r).continuous.comp
    (kpNumberFieldAdelicProjection_continuous D hOpen hπ)
  have hq := QuotientGroup.isQuotientMap_mk (kpSplitCentreLift D)
  obtain ⟨d,hd⟩ := exists_kpTraceSplitEquiv δ q j hc hq.continuous
    (QuotientGroup.mk'_surjective _) hj (by rw [QuotientGroup.ker_mk', hker])
  have hdj (t) : d (j t) = (t, 1) := by
    rw [hd, show δ (j t) = t from hj t]
    have he : j t ∈ kpSplitCentreLift D := by rw [hker]; exact ⟨t, rfl⟩
    rw [show q (j t) = 1 from (QuotientGroup.eq_one_iff _).mpr he]
  have hnorm (m : M) (x : H) : ‖R m x‖ = ‖x‖ := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
    exact (kpL2RightTranslate ν hν g).norm_map x
  have hcont (x : H) : Continuous fun m => R m x := by
    apply hq.continuous_iff.mpr
    exact continuous_kpL2RightAction_orbit hν hσ hOpen hπ hr hA x
  have : SecondCountableTopology ℝ≥0ˣ :=
    (Units.isEmbedding_val₀ : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0)).secondCountableTopology
  let : BorelSpace ℝ≥0ˣ := ⟨rfl⟩
  apply hT.traceClass_of_split d (coverHaarMeasure cov) α hnorm hcont hk hK
  · funext m
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective (kpSplitCentreLift D) m
    have ha := kpTraceSplitAverage_apply d α j hdj k g
    rw [hd] at ha
    exact (havg g).trans ha.symm
  · intro B hB
    apply ht B
    intro x
    rw [hB]
    unfold kpTraceCoverIntegral
    refine integral_congr_ae (Eventually.of_forall fun g => ?_)
    dsimp only
    rw [hd]
    rfl

private theorem continuous_compact_span {X : Type*} [TopologicalSpace X] [T2Space X]
    {S : Set (X → ℂ)} (h : ∀ f ∈ S, Continuous f ∧ HasCompactSupport f)
    {k : X → ℂ} (hk : k ∈ Submodule.span ℂ S) : Continuous k ∧ HasCompactSupport k := by
  induction hk using Submodule.span_induction with
  | mem f hf => exact h f hf
  | zero => exact ⟨continuous_const, HasCompactSupport.zero⟩
  | add f g _ _ hf hg => exact ⟨hf.1.add hg.1, hf.2.add hg.2⟩
  | smul c f _ hf => exact ⟨continuous_const.smul hf.1,
      HasCompactSupport.smul_left (f := fun _ => c) hf.2⟩

variable {v : Global.FinitePlace K} {B : Type u} [CommGroup B]
  {τ : CentralTwoCocycle (GeneralLinear r (HeightOneSpectrum.adicAbv K v).Completion) B}
  [TopologicalSpace τ.Extension] [MeasurableSpace τ.Extension]
  (e : (D.localCocycle (.inl v)).Extension ≃* τ.Extension)
  [IsTopologicalGroup τ.Extension] [BorelSpace τ.Extension]

include hOpen hπ hσ hν in
/-- A supercusp factor in the right factors of convolution products gives a trace-class
cut operator with discrete image, after averaging out split scalars. -/
theorem kpTraceIsSplitAverage.supercuspProduct (he : IsHomeomorph e)
    (heq : ∀ a, projection τ (e a) = a.right) (hr : r ≠ 0) (hA : ∀ a : A, a ^ n = 1)
    (hne : ν ≠ 0) [IsFiniteMeasure ν] (α : Measure ℝ≥0ˣ) [α.IsHaarMeasure] :
    letI := D.adelicTopology
    letI := D.adelic_isTopologicalGroup hOpen
    letI : MeasurableSpace E := borel E
    letI : BorelSpace E := ⟨rfl⟩
    ∀ [T2Space M] [LocallyCompactSpace M] [SecondCountableTopology M]
      [DiscreteTopology Γ] [MeasurableSpace M] [BorelSpace M]
      (dm : Measure M) [dm.IsHaarMeasure] [dm.IsMulRightInvariant] (s : KPTraceCentralTest Γ)
      (T : H →L[ℂ] H), s.RealizesCut dm R T →
      ∀ k ∈ Submodule.span ℂ {k : E → ℂ | ∃ (f g : E → ℂ) (u : τ.Extension → ℂ),
        IsCoverTestFunction (kpCoverProjection D) f ∧ IsCoverTestFunction (kpCoverProjection D) g ∧
        HasCoverFactor D v g (u ∘ e) ∧ IsCoverSupercuspForm τ u ∧
        k = convolutionIntegral (coverHaarMeasure cov) f g},
      kpTraceIsSplitAverage D α k s.f → IsTraceClass T ∧
        (∀ x, T x ∈ discretePart (kpL2RightAction ν hν)) ∧ kpTraceOperatorTrace Γ dm s.cut (operatorTrace T) := by
  let := D.adelicTopology
  let := D.adelic_isTopologicalGroup hOpen
  let : MeasurableSpace E := borel E
  let : BorelSpace E := ⟨rfl⟩
  let := (cov).t2Space
  intro _ _ _ _ _ _ dm _ _ s T hT k hk hf
  have hkc : Continuous k ∧ HasCompactSupport k := by
    refine continuous_compact_span ?_ hk
    rintro _ ⟨f,g,u,hf,hg,_,_,rfl⟩
    let hs := (isConnectedReductive_generalLinear K (Fin r)).smoothDimension_spec
    let hc := adelicDifferentialCommutator_of_smooth K (kpLinearScheme K r) hs
    have hfg := isCoverTestFunction_convolutionIntegral cov hs hc hf hg
    exact ⟨hfg.1.1, hfg.2.1⟩
  have ht := kpTraceIsSplitAverage.traceClass D hOpen hπ σ hσ hν hr hA α dm s T hT k hkc.1 hkc.2 hf
    (kpTraceSupercuspProduct_traceClass D e hOpen hπ σ hσ hν he heq hr hA hne k hk)
  exact ⟨ht, kpSplitCentreQuotientAction.discrete_range hT.1 ht, hT.2.2.2 ht⟩

end Langlands.KazhdanPatterson
