import Langlands.Covering.KazhdanPatterson.KPLinearLabelWord
import Langlands.Covering.KazhdanPatterson.KPFullTraceTest
import Langlands.Covering.KazhdanPatterson.KPTraceTestSpectrum
import Langlands.Covering.KazhdanPatterson.KPTraceCentralLabels
import Langlands.Covering.KazhdanPatterson.KPJointCoverCell
import Langlands.Analysis.OperatorTraceIsometry

/-! # Localizing the labelled word traces on the two quotients -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option quotPrecheck false
namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Filter Langlands.Analysis.OperatorIdeals RankTwoMoments
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped _root_.Topology CompactlySupported

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

/-- A normalized trace obtained by projecting the input of a bounded operator.
Only the projected operator is required to be trace class. -/
def IsKPProjectedTrace (A : E →L[ℂ] E) (P : Submodule ℂ E) [CompleteSpace P] (c z : ℂ) : Prop :=
  IsTraceClass (A ∘L P.starProjection) ∧ z = c * operatorTrace (A ∘L P.starProjection)

namespace IsKPProjectedTrace
variable {A : E →L[ℂ] E} {P : Submodule ℂ E} [CompleteSpace P] {c z : ℂ}

theorem smul (h : IsKPProjectedTrace A P c z) (a : ℂ) :
    IsKPProjectedTrace (a • A) P c (a * z) := by
  unfold IsKPProjectedTrace
  rw [ContinuousLinearMap.smul_comp, operatorTrace_smul _ _ h.1, h.2, mul_left_comm]
  exact ⟨isTraceClass_smul _ _ h.1, rfl⟩

/-- The cell diagonal of the projected operator recovers the selected trace
for every family of measurable cutoffs with vanishing omitted volume. -/
theorem diagonal_limit (h : IsKPProjectedTrace A P c z)
    {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (b : PeriodCells X)
    {ι : Type*} {l : Filter ι} {D : ι → Set X} (hm : ∀ i, MeasurableSet (D i))
    (ho : Tendsto (fun i => ν (D i)ᶜ) l (𝓝 0)) :
    Tendsto (fun i => c * ∫ x in D i, b.diagonal (isometryConj U (A ∘L P.starProjection)) x ∂ν)
      l (𝓝 z) := by
  obtain ⟨d,hd,he,ht⟩ := b.trace_diagonal _ (isTraceClass_isometryConj U _ h.1)
  have hd' : b.diagonal (isometryConj U (A ∘L P.starProjection)) =ᵐ[ν] d :=
    ht.mono fun _ hx => hx.limUnder_eq
  have hs := hd.tendsto_setIntegral_nhds_zero (s := fun i => (D i)ᶜ) ho
  have hl := (tendsto_const_nhds (x := ∫ x, d x ∂ν)).sub hs
  rw [sub_zero] at hl
  rw [operatorTrace_isometryConj _ _ h.1] at he
  rw [h.2, ← he]
  refine (hl.const_mul c).congr' (Eventually.of_forall fun i => ?_)
  dsimp only
  rw [integral_congr_ae (ae_restrict_of_ae (s := D i) hd'), ← integral_add_compl (hm i) hd,
    add_sub_cancel_right]

/-- When the full action is a quotient convolution, subtract the cell diagonal
of the orthogonal complement from its geometric period before taking the limit. -/
theorem period_limit (h : IsKPProjectedTrace A P c z)
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G} [DiscreteTopology Γ]
    [MeasurableSpace (LeftQuotient Γ)] [BorelSpace (LeftQuotient Γ)]
    {μ : Measure G} [μ.IsHaarMeasure] {ν : Measure (LeftQuotient Γ)} [IsFiniteMeasure ν]
    {hν : IsCompatible Γ μ Measure.count ν} {f : C_c(G, ℂ)}
    (U : E ≃ₗᵢ[ℂ] Lp ℂ 2 ν) (hu : isometryConj U A = kpQuotientConvolution Γ μ ν hν f)
    (b : PeriodCells (LeftQuotient Γ)) {D : ℝ → Set (LeftQuotient Γ)}
    (hm : ∀ i, MeasurableSet (D i)) (hk : ∀ i, IsCompact (D i))
    (ho : Tendsto (fun i => ν (D i)ᶜ) atTop (𝓝 0)) :
    Tendsto (fun i => c * ((∫ x in D i, twistedKernelDiagonal Γ (MonoidHom.id G)
      (fun _ a => a) f x ∂ν) - ∫ x in D i, b.diagonal (isometryConj U (A ∘L Pᗮ.starProjection)) x ∂ν))
      atTop (𝓝 z) := by
  have he : kpQuotientConvolution Γ μ ν hν f = isometryConj U (A ∘L P.starProjection) +
      isometryConj U (A ∘L Pᗮ.starProjection) := by
    rw [← hu]
    ext1 y
    obtain ⟨x,rfl⟩ := U.surjective y
    rw [add_apply, isometryConj_apply, isometryConj_apply, isometryConj_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply, ← map_add, ← map_add,
      Submodule.starProjection_add_starProjection_orthogonal]
  have ht := kpQuotientConvolution.cutoff Γ μ ν hν f b (isTraceClass_isometryConj U _ h.1) he hm hk ho
  rw [operatorTrace_isometryConj _ _ h.1] at ht
  rw [h.2]
  exact ht.const_mul c

end IsKPProjectedTrace

section Ordinary
open _root_.MeasureTheory Global Automorphic CompletionPadic Langlands.Unramified
open Langlands.BaseChange Langlands.Correspondence Langlands.TraceFormula

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {r : ℕ}
open _root_.CategoryTheory _root_.AlgebraicGeometry Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Analysis Langlands.Analysis.OperatorIdeals
open GroupSchemeFunctions DiscreteHeckeIsolation
open scoped _root_.CategoryTheory.MonObj

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)
private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)
open HarmonicAnalysis ArchimedeanGL
variable (d : KPLinearIndex K r → ℝ) (t : ℝ)
variable (V : Finset (FinitePlace K)) (g : SmoothCompactKernel K (r+1))
  (f : ∀ v : FinitePlace K, SchwartzBruhat (PlaceGroupPoints K
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of K)) (.inr v)))

/-- The ordinary input projection selects the closed sum of the labelled cuspidal spaces. -/
theorem kpLinearRestrictedWordTrace.projected (l : List ({v // v ∉ V} × Fin (r+2) × Bool)) :
    IsKPProjectedTrace (kpTraceAmbientWord l ∘L kpLinearRestrictedAction V g f)
      (kpLinearLabelSpace d t) (kpLinearNormalization K r) (kpLinearRestrictedWordTrace V g f d t l) :=
  ⟨kpLinearLabelWord.traceClass d t V g f l, kpLinearRestrictedWordTrace.eq_label d t V g f l⟩
end Ordinary

open _root_.MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
variable {K : Type} [Field K] [NumberField K] {r : ℕ}
open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)
namespace KPTraceCoverData

variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
    (C : KPTraceCoverData hζ (r+1) c) (V : Finset (Global.FinitePlace K))
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
        kpNumberFieldTamePlaces (K := K) n)
    (ϖ : ∀ w : {v // v ∉ V}, (HeightOneSpectrum.adicAbv K w.val).Completionˣ)
    (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r+1) c)
    (D : ∀ v : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ)))
local notation "W" => {v // v ∉ V}
local notation "Gv" => fun v : V => (kpFinitePlaceTwistedCocycle hζ v.val c C.hc C.ρ).Extension
open Langlands.Global.ArchimedeanGL
variable [MeasurableSpace (InfiniteAdelicGL K (r+1))] [BorelSpace (InfiniteAdelicGL K (r+1))]
  (m : Measure (InfiniteAdelicGL K (r+1))) [m.IsHaarMeasure]

/-- Central labels give the projected trace for every word and every infinite kernel. -/
theorem traceTest_projected :
    letI := C.topology
    letI : ∀ v, TopologicalSpace ((Gv) v) := fun v => (D v).topology
    letI : ∀ v, MeasurableSpace ((Gv) v) := fun _ => borel _
    ∀ (ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift))
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (B : Set (Submodule ℂ (Lp ℂ 2 ν))) (δ : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ)
      (μ : ∀ v, Measure ((Gv) v)) [∀ v, (μ v).IsHaarMeasure]
      (ft : ∀ v, SchwartzBruhat ((Gv) v)) (_hne : ν ≠ 0) (_hl : C.TraceCentralLabels ν hν B δ)
      (g : SmoothCompactKernel K (r+1)) (l : List (W × Fin (r+2) × Bool)),
    IsKPProjectedTrace (C.tameWordOperator V hv ϖ hν l ∘L C.fullTraceTest hr h1 V D m ν hν μ ft g)
      (kpLabelSpace hν C.ε.val B δ t) 1
      (operatorTrace (C.tameWordOperator V hv ϖ hν l ∘L C.traceTest hr h1 V D m ν hν B δ t μ ft g)) := by
  let := C.topology
  let : ∀ v, TopologicalSpace ((Gv) v) := fun v => (D v).topology
  let : ∀ v, MeasurableSpace ((Gv) v) := fun _ => borel _
  intro ν hν hfin B δ t μ hμ ft hne hl g l
  have hs := C.traceLevelSmoothing_of_centralLabels hr h1 V D m hv ν hν B δ hne hl t
  have ht := C.traceTest_traceClass hr h1 V D m ν hν B δ t μ ft g hs
  unfold IsKPProjectedTrace
  rw [ContinuousLinearMap.comp_assoc, ← C.traceTest_eq_full hr h1 V D m ν hν B δ t μ ft g, one_mul]
  exact ⟨isTraceClass_postcomp _ _ ht, rfl⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
