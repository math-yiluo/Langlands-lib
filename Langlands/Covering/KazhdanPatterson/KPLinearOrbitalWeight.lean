import Langlands.Covering.KazhdanPatterson.KPLinearMatchedWeight
import Langlands.Covering.KazhdanPatterson.KPMatchedTraceProduct

/-! # Orbital matching and prescribed weights at the displayed finite places -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity CompletionPadic
open Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  kpGlobalLiftRationalGroup kpGlobalLiftContinuousGroup kpGlobalLiftSmoothGroup
  kpGlobalLiftFormsGroup kpGlobalLiftStableGroup kpGlobalLiftOperatorGroup

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] {r : ℕ}
variable {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {c : ℤ}
  {hc : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup (r + 1) (placeCompletion K w))}
  {ρ : ∀ w : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection (r + 1) (placeCompletion K w)).ker →* rootsOfUnity n K}
  {ε : rootsOfUnity n K →* ℂˣ} {hε : Function.Injective ε}
  {v : HeightOneSpectrum (𝓞 K)}

open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

set_option hygiene false in
local notation "L" => (HeightOneSpectrum.adicAbv K v).Completion
set_option hygiene false in
local notation "T" => kpFinitePlaceTwistedCocycle hζ v c hc ρ
set_option hygiene false in
local notation "G" => (T).Extension

open Langlands.TraceFormula Langlands.Global.ArchimedeanGL Langlands.Analysis.OperatorIdeals
open Langlands.Automorphic.DiscreteHeckeIsolation Langlands.Automorphic.OperatorDeterminantSlice
open GeneralLinearLocalChart
open _root_.CategoryTheory _root_.AlgebraicGeometry
open Langlands.GroupScheme

private local instance (K : Type) [Field K] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of K)

private local instance (K : Type) [Field K] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of K)

variable (e : ∀ p : Global.FinitePlace K, FiniteCompletion K p ≃+* (HeightOneSpectrum.adicAbv K p).Completion)
  (he : ∀ p, Continuous (e p) ∧ Continuous (e p).symm)

set_option hygiene false in
local notation "M" => fun p : Global.FinitePlace K => GeneralLinear (r + 1) (HeightOneSpectrum.adicAbv K p).Completion

private local instance (p : Global.FinitePlace K) : MeasurableSpace (M p) := borel _
private local instance (p : Global.FinitePlace K) : BorelSpace (M p) := ⟨rfl⟩
private local instance (p : Global.FinitePlace K) : T2Space (M p) := LocalFieldTopology.generalLinear_t2Space _ _
private local instance (p : Global.FinitePlace K) : LocallyCompactSpace (M p) :=
  LocalFieldTopology.generalLinear_locallyCompactSpace _ _
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace (M p) :=
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace _ _
open scoped CategoryTheory.MonObj in
private local instance (p : Global.FinitePlace K) : (kpLinearCompletionHaar e he r p).IsHaarMeasure :=
  (kpLinearCompletionChart p (e p) (he p).1 (he p).2 r).isHaarMeasure_map (localHaar K r p)

variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

open scoped NNReal
open HarmonicAnalysis.Distribution (IsAntiGenuine)
open NormalizedTwoCocycle.Extension (inl projection_surjective)

/-- The unscaled match in the finite-place coordinates of the global cover. -/
def KPLinearOrbitalMatch (D : LocalSplitData (projection T)) :
    letI := D.topology
    SchwartzBruhat (M v) → SchwartzBruhat G → Prop := by
  let := D.topology
  exact fun f ft => KPStarOrbitalMatch (kpFinitePlace_natCast_ne_zero v)
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c f ft

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff in
theorem kpLinearTraceTransfer_of_orbital (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (D : LocalSplitData (projection T)) (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (s : ℝ≥0), μ.map (projection T) = s • kpLinearCompletionHaar e he r v →
    ∀ (ft : SchwartzBruhat G) (f : SchwartzBruhat (M v)),
      IsAntiGenuine (inl T) (kpFinitePlaceCoefficientCharacter hζ v ε hε).val ft →
      KPLinearOrbitalMatch D f ft →
      KPLinearTraceTransfer e he D ε hε μ ft (kpMatchedTraceScale L (r + 1) n c s • f) := by
  let := D.topology
  let : MeasurableSpace G := borel _
  intro μ hμ s hs ft f ha hm
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : Fintype (rootsOfUnity n L) := Fintype.ofFinite _
  have key := kpLiftTrace_of_averagedMatch
    (hn := kpFinitePlace_natCast_ne_zero v) (hA := kpFinitePlace_rootsOfUnity_pow v)
    (H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (hc := hc (.inl v))
    (ψ := kpFinitePlaceKernelCharacter hζ v ρ) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (.inr rfl) (Nat.succ_pos r) (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (Nat.succ_lt_succ hr) h1 D (kpFinitePlaceCoefficientCharacter hζ v ε hε)
  exact @key μ hμ (kpLinearCompletionHaar e he r v) (by infer_instance) s hs ft f
    (KPStarOrbitalMatch.averaged (ε := kpFinitePlaceCoefficientCharacter hζ v ε hε) hm ha)

omit [CompactSpace (AdeleQuotient K)] in
theorem kpLinearOrbitalMatch_exists (h1 : KPMezoAssumptionOne n (r + 1) c)
    (D : LocalSplitData (projection T)) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ft : SchwartzBruhat G),
      ∃ (s : ℝ≥0) (f : SchwartzBruhat (M v)),
        μ.map (projection T) = s • kpLinearCompletionHaar e he r v ∧ KPLinearOrbitalMatch D f ft := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ hμ ft
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := LocalFieldTopology.generalLinear_secondCountableTopology L (r + 1)
  have hn := kpFinitePlace_natCast_ne_zero (n := n) v
  have : Finite (projection T).ker := finite_ker_projection T hn
  have : SecondCountableTopology G := D.secondCountableTopology (projection_surjective T)
  have : (μ.map (projection T)).IsHaarMeasure := Measure.isHaarMeasure_map μ (projection T)
    D.continuous_projection (projection_surjective T)
    (isProperMap_iff_tendsto_cocompact.mp (isProperMap_projection T D hn)).2
  obtain ⟨f, hf⟩ := kpMatrixPowerTransfer h1 (Nat.succ_pos r) ((mem_primitiveRoots (NeZero.pos n)).mp
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v).choose_spec) hn
    (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
    (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) D ft
  exact ⟨_, f, Measure.isMulLeftInvariant_eq_smul _ _, hf⟩

variable (V : Finset (Global.FinitePlace K))
  (D : ∀ p : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ)))
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option hygiene false in
local notation "B" => fun p : V => (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ).Extension

set_option hygiene false in
local notation "Fv" => fun p : Global.FinitePlace K => (HeightOneSpectrum.adicAbv K p).Completion

include hcoeff in
/-- The same displayed ordinary tests satisfy the unscaled orbital identities
and, after scaling, all the prescribed linear weights. -/
theorem kpLinearOrbitalWeight (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (hv : ∀ w : {v // v ∉ V}, (Sum.inl w.val : KTheory.NumberFieldPlace K) ∈
      kpNumberFieldTamePlaces (K := K) n) :
    letI : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
    letI : ∀ p, MeasurableSpace (B p) := fun _ => borel _
    ∀ (μ : ∀ p, Measure (B p)) [∀ p, (μ p).IsHaarMeasure] (ft : ∀ p, SchwartzBruhat (B p)),
      (∀ p : V, IsAntiGenuine (inl (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ))
        (kpFinitePlaceCoefficientCharacter hζ p.val ε hε).val (ft p)) →
    ∃ (s : V → ℝ≥0) (f : ∀ p : V, SchwartzBruhat (M p.val)),
      (∀ p : V, (μ p).map (projection (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ)) =
          s p • kpLinearCompletionHaar e he r p.val ∧ KPLinearOrbitalMatch (D p) (f p) (ft p)) ∧
      ((kpInfinitePowerScale K (r + 1) n : ℂ) *
        ∏ p : V, kpMatchedTraceScale (Fv p.val) (r + 1) n c (s p) = ∏ p : V, (s p : ℂ)) ∧
      KPLinearMatchedWeight e he V D ε hε μ ft
        (fun p => kpMatchedTraceScale (Fv p.val) (r + 1) n c (s p) • f p) := by
  let : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
  let : ∀ p, MeasurableSpace (B p) := fun _ => borel _
  intro μ hμ ft ha
  choose s f hf using fun p => kpLinearOrbitalMatch_exists e he h1 (D p) (μ p) (ft p)
  refine ⟨s, f, hf, kpMatchedTraceScale_product (Nat.succ_lt_succ hr) h1 V hv s, ?_⟩
  refine @kpLinearWeight_of_transfer K _ _ _ r n _ hζ c hc ρ e he V D ε hε μ hμ ft
    (fun p => kpMatchedTraceScale (Fv p.val) (r + 1) n c (s p) • f p) ?_
  intro p
  exact kpLinearTraceTransfer_of_orbital e he hcoeff hr h1 (D p) ε hε (μ p) (s p)
    (hf p).1 (ft p) (f p) (ha p) (hf p).2

end Langlands.KazhdanPatterson
