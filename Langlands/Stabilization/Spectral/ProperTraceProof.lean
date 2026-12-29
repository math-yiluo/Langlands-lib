import Langlands.Stabilization.Spectral.ProperTrace
import Langlands.Stabilization.Spectral.CharacterSpectrumProof
import Langlands.Stabilization.Spectral.InducedSliceProof
import Langlands.Stabilization.Spectral.ProperCoefficientProof
import Langlands.Stabilization.Spectral.ProperRemainderIdentificationProof
import Langlands.Stabilization.Spectral.SliceTraceClassProof
import Langlands.Analysis.TraceNormBoundsProof
import Langlands.Global.AdelicIntertwiningNormalizedLevi
import Langlands.TraceFormula.Ordinary.HeckeSlices
import Langlands.TraceFormula.TwistedDiscrete.InducingTraceProof
import Langlands.TraceFormula.TwistedDiscrete.ProperLevi.StandardAtZeroProof
import Langlands.TraceFormula.TwistedDiscrete.SmoothHeightLift

/-! # Inverting the proper traces independently of the ambient spectrum -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme Langlands.QuotientIntegration
open Langlands.Shimura Langlands.Shimura.LevelHecke
open Langlands.TraceFormula Langlands.TraceFormula.TwistedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.Ordinary

open Langlands.Endoscopy.RationalPullback Langlands.Analysis
open Langlands.Analysis.OperatorIdeals Langlands.HarmonicAnalysis

namespace Langlands.Stabilization.Spectral

universe u w

set_option maxHeartbeats 400000 in
private theorem invertBlock
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (S : Slice B)
    {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [TopologicalSpace.SeparableSpace E]
    {ρ : Representation ℂ (AdelicGroupPoints F G) E} (hρ : ∀ g y, ‖ρ g y‖ = ‖y‖)
    (hm : ∀ y, AEStronglyMeasurable (fun g => ρ g y) Measure.haar)
    (hz : ∀ x y, ρ (B.lift x) y = y)
    {J : Type} {W : J → Submodule ℂ E} [∀ j, CompleteSpace (W j)] (j : J) (U : E ≃ₗᵢ[ℂ] E)
    (v : CompactTest F G) (hr : S.FourierRegular v.val)
    (hT : TraceNormEstimate (fun i p => summandCompression (W i)
      (testOperator Measure.haar ρ hρ (aestronglyMeasurable_boundedAction Measure.haar hρ hm)
        (B.test v.val p) (B.integrable_test v.integrable p) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap)))
    (hms : ∀ y, AEStronglyMeasurable (fun g => boundedAction ρ hρ g y) S.measure)
    (hk : Integrable (fun g => B.splitTest v.val (g, 0)) S.measure) :
    let Z := summandCompression (W j) (testOperator S.measure ρ hρ hms
      (fun g => B.splitTest v.val (g, 0)) hk ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap)
    let T := fun p => summandCompression (W j)
      (testOperator Measure.haar ρ hρ (aestronglyMeasurable_boundedAction Measure.haar hρ hm)
        (B.test v.val p) (B.integrable_test v.integrable p) ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap)
    IsTraceClass Z ∧ Integrable (fun p => operatorTrace (T p)) ∧
      (∫ p, operatorTrace (T p)) = operatorTrace Z := by
  intro Z T
  have he (p : A) : T p = summandCompression (W j)
      (heightTwistedOperator S.measure hρ (S.orbit hm hz) (S.integrable_splitTest v.integrable) p ∘L
        U.toContinuousLinearEquiv.toContinuousLinearMap) := by
    change summandCompression (W j) (integratedOperator Measure.haar hρ hm
      (B.test v.val p) (B.integrable_test v.integrable p) ∘L
      U.toContinuousLinearEquiv.toContinuousLinearMap) = _
    rw [S.integrated_eq hm hz hρ v.integrable]
  obtain ⟨r, b, _⟩ := exists_hilbertBasis ℂ (W j)
  have : Countable r := countable_of_hilbertBasis b
  have hinput : FourierInput S.measure hρ (S.orbit hm hz) (S.integrable_splitTest v.integrable)
      hr.1 hr.2 (W j) U.toContinuousLinearEquiv.toContinuousLinearMap b := by
    apply sliceTraceClass traceNormBounds
    · intro p
      dsimp only
      rw [← he]
      exact hT.2.1 j p
    · obtain ⟨_, _, g, hg, _, hle⟩ := hT
      refine ⟨g j, hg j, (hle j).mono fun p hp => ?_⟩
      dsimp only
      rw [← he]
      exact hp r b
  refine ⟨hinput.2.1, ?_⟩
  simp_rw [he]
  exact hinput.integral_trace

set_option maxHeartbeats 400000 in
private theorem properEstimates
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hs : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (S : Slice B)
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))
    {labels : Set (Label F G hs)} (hd : DistinctLabels labels V) {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
    {HP : κ → Type} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)]
    {HQ : (Σ l, RegularClass (levi l)) → Type} [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
      (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
    (hz : ∀ l x y, P.ρP l (B.lift x) y = y)
    (Q : ∀ l, CountedDiscreteSpectrum hs (P.ρP l)) (f : CompactTest F G) :
    ∀ i, TraceNormEstimate (fun (j : labels) p => (piDisc j.val L.L V B P f.integrable p).proper i) := by
  obtain ⟨U, hU, hfix⟩ := f.exists_level
  have rows := fun l => (Q l).rows (P.norm_ρP l) B L.L V hd (compact_outside L V) L.eventual hU
  intro i
  exact (rows i.1).some.traceNormEstimate (P.norm_ρP i.1) (P.aestronglyMeasurable i.1)
    (P.twistOp i) (finiteLevel_compact hU) f hfix S (hz i.1)

set_option maxHeartbeats 450000 in
private theorem invertProper
    {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] {d : ℕ}
    {hs : SmoothOfRelativeDimension d G.X.hom} {hG : IsConnectedReductive G}
    {A : Type u} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {B : Datum hG A} (S : Slice B)
    (L : AdelicLevels F G) (V : Finset (Langlands.Global.FinitePlace F))
    {labels : Set (Label F G hs)} (s : labels) {κ : Type w}
    {levi : κ → LeviDatum (AdelicGroupPoints F G) (AdelicGroupPoints.rationalSubgroup F G) B.θ}
    {HP : κ → Type} [∀ l, NormedAddCommGroup (HP l)] [∀ l, InnerProductSpace ℂ (HP l)]
    [∀ l, CompleteSpace (HP l)]
    {HQ : (Σ l, RegularClass (levi l)) → Type} [∀ i, NormedAddCommGroup (HQ i)]
    [∀ i, InnerProductSpace ℂ (HQ i)] [∀ i, CompleteSpace (HQ i)]
    (P : ProperTerms (Measure.haar : Measure (AdelicGroupPoints F G)) B.θ B.ω B.a
      (AdelicGroupPoints.rationalSubgroup F G) levi HP HQ)
    (f : CompactTest F G) (i : Σ l, RegularClass (levi l)) [TopologicalSpace.SeparableSpace (HP i.1)]
    (hz : ∀ x y, P.ρP i.1 (B.lift x) y = y)
    (hms : ∀ y, AEStronglyMeasurable (fun g => boundedAction (P.ρP i.1) (P.norm_ρP i.1) g y) S.measure)
    (est : TraceNormEstimate (fun (j : labels) p => (piDisc j.val L.L V B P f.integrable p).proper i))
    (hr : S.FourierRegular f.val) (hk : Integrable (fun g => B.splitTest f.val (g, 0)) S.measure) :
    let W := selectedSpan ((selected s.val L.L V B P).selected i.1)
    let X := summandCompression W (testOperator S.measure (P.ρP i.1) (P.norm_ρP i.1) hms
      (fun g => B.splitTest f.val (g, 0)) hk ∘L
      (P.twistOp i).toContinuousLinearEquiv.toContinuousLinearMap)
    let Z := fun p => (piDisc s.val L.L V B P f.integrable p).proper i
    IsTraceClass X ∧ Integrable (fun p => operatorTrace (Z p)) ∧
      (∫ p, operatorTrace (Z p)) = operatorTrace X := by
  exact invertBlock (W := fun j : labels => selectedSpan ((selected j.val L.L V B P).selected i.1))
    S (P.norm_ρP i.1) (P.aestronglyMeasurable i.1) hz s (P.twistOp i) f hr est hms hk

set_option maxHeartbeats 450000 in
/-- Induce the Levi estimates, invert the selected compressions, and sum with
exactly the coefficients of the realized proper terms. -/
theorem properTrace : ProperTraceStatement.{u,w} := by
  intro F _ _ G _ _ _ A _ _ _ _ _ D B κ R h _ _ ht S L V labels hd s f P Z
  have hi (l : κ) := InducingParabolic.inducingTrace (R.P l) (R.source h l).right (ht l)
  let Q : ∀ l, CountedDiscreteSpectrum D.hsmooth (P.ρP l) := fun l =>
    ((characterSpectrum D.hsmooth _ B.ξ B.continuous_ξ B.normOne).2.2 (hi l).2.1.some).choose
  have hθ : ∀ g ∈ canonicalSubgroup F G, B.θ g ∈ canonicalSubgroup F G := by
    obtain ⟨e, he⟩ := R.geometric.1
    intro g hg
    rw [he]
    exact map_mem_canonicalSubgroup e hg
  have hz : ∀ l x y, P.ρP l (B.lift x) y = y := fun l x =>
    (inducedSlice (R.P l)).2 (R.source h l) _ (B.lift_mem x)
      (B.fixed _ (B.lift_mem x) (B.theta_lift hθ x))
  have est : ∀ i, TraceNormEstimate (Z i) := properEstimates S L V hd P hz Q f
  have iden := properRemainderIdentification properCoefficient standardAtZero R h s.val L.L V f.integrable
  have hr := S.fourierRegular_of_adelicSmooth D.hsmooth f.property.1 f.property.2.1
  have hk := integrable_slice S.measure (S.integrable_splitTest f.integrable) hr.1 hr.2
  refine ⟨(iden 0).2.1, (iden 0).2.2.1, fun i => ⟨est i, (est i).absolute traceNormBounds⟩, hk, ?_⟩
  intro X
  have inv (i : R.Pair) : IsTraceClass (X i) ∧ Integrable (fun p => operatorTrace (Z i s p)) ∧
      (∫ p, operatorTrace (Z i s p)) = operatorTrace (X i) := by
    let := (inducedSlice (R.P i.1)).1
    exact invertProper S L V s P f i (hz i.1) ((R.source h i.1).measurable S.measure) (est i) hr hk
  refine ⟨fun i => ⟨(inv i).1, (inv i).2.2⟩, ?_⟩
  intro T J hT hJ t
  have he : t = fun p => ∑ i : R.Pair, ((R.levi i.1).coefficient i.2.val : ℂ) *
      operatorTrace (Z i s p) := by
    funext p
    refine ((iden p).2.2.2 T J hT hJ).symm.trans ?_
    exact congrArg (fun D' => D'.remainder (B.test f.val) (B.integrable_test f.integrable) p)
      (R.selected_terms h s.val L.L V).symm
  rw [he]
  exact integral_weighted_sum (fun i : R.Pair => ((R.levi i.1).coefficient i.2.val : ℂ))
    (fun i p => operatorTrace (Z i s p)) (fun i => operatorTrace (X i))
    (fun i => (inv i).2.1) (fun i => (inv i).2.2)

end Langlands.Stabilization.Spectral
