import Langlands.Covering.KazhdanPatterson.KPRegularLiftTrace
import Langlands.Covering.KazhdanPatterson.KPLinearFactorTransport

/-! # Linear coefficients from regular tests on the finite covers -/

set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192
noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Global GeneralLinear Automorphic NumberField IsDedekindDomain KTheory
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

open JacquetLanglands (IsRegularSemisimple)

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

/-- The matching condition at a single displayed place, using the Haar
measure of the restricted product in completion coordinates. -/
def KPLinearTraceTransfer (D : LocalSplitData (projection T))
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    (μ : Measure G) → [μ.IsHaarMeasure] → SchwartzBruhat G → SchwartzBruhat (M v) → Prop := by
  let := D.topology
  have := D.isTopologicalGroup
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  intro μ _ ft f
  exact ∀ {U W : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup W] [Module ℂ W]
    {τ : Representation ℂ G U} {π : Representation ℂ (M v) W},
    IsKPCharacterLift (kpFinitePlace_natCast_ne_zero v)
      (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 hc ρ)
      (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) c D
      (kpFinitePlaceCoefficientCharacter hζ v ε hε) τ π →
    ∀ (ht : IsAdmissible τ) (hπ : IsAdmissible π),
      Character.distribution μ τ ht ft = Character.distribution (kpLinearCompletionHaar e he r v) π hπ f

variable (hcoeff : ∀ w : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1 + 1))
    (a b : (placeCompletion K w)ˣ), ρ w (typeASteinbergDefect α a b) =
      (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹)

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff in
theorem kpLinearTraceTransfer_regular (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c)
    (D : LocalSplitData (projection T)) (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε) :
    letI := D.topology
    letI : MeasurableSpace G := borel _
    ∀ (μ : Measure G) [μ.IsHaarMeasure] (ft : SchwartzBruhat G),
      (∀ y, ft y ≠ 0 → IsRegularSemisimple (projection T y)) →
      ∃ f, KPLinearTraceTransfer e he D ε hε μ ft f := by
  let := D.topology
  let : MeasurableSpace G := borel _
  intro μ hμ ft hft
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K _).injective
  let : Fintype (rootsOfUnity n L) := Fintype.ofFinite _
  have key := kpRegularLiftTrace
    (hn := kpFinitePlace_natCast_ne_zero v) (hA := kpFinitePlace_rootsOfUnity_pow v)
    (H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v) (hc := hc (.inl v))
    (ψ := kpFinitePlaceKernelCharacter hζ v ρ) (primitiveRoots_finitePlaceCompletion_nonempty hζ v)
    (.inr rfl) (Nat.succ_pos r) (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v ρ hcoeff)
    (Nat.succ_lt_succ hr) h1 D (kpFinitePlaceCoefficientCharacter hζ v ε hε)
  obtain ⟨_, htr⟩ := @key μ hμ (kpLinearCompletionHaar e he r v) (by infer_instance)
  obtain ⟨f, _, hf⟩ := htr ft hft
  exact ⟨f, @hf⟩

variable (V : Finset (Global.FinitePlace K))
  (D : ∀ p : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ)))
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option hygiene false in
local notation "B" => fun p : V => (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ).Extension

/-- The linear restricted weight has the prescribed value on every member of
the spherical family as soon as the local tests give simultaneous transfer. -/
theorem kpLinearWeight_of_transfer :
    letI : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
    haveI : ∀ p, IsTopologicalGroup (B p) := fun p => (D p).isTopologicalGroup
    haveI : ∀ p, T2Space (B p) := fun p => (D p).t2Space
    haveI : ∀ p, LocallyCompactSpace (B p) := fun p => (D p).locallyCompactSpace
    haveI : ∀ p, TotallyDisconnectedSpace (B p) := fun p => (D p).totallyDisconnectedSpace
    letI : ∀ p, MeasurableSpace (B p) := fun _ => borel _
    haveI : ∀ p, BorelSpace (B p) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ p, Measure (B p)) [∀ p, (μ p).IsHaarMeasure]
      (ft : ∀ p, SchwartzBruhat (B p)) (f : ∀ p : V, SchwartzBruhat (M p.val)),
    (∀ p, KPLinearTraceTransfer e he (D p) ε hε (μ p) (ft p) (f p)) →
    ∀ (g : SmoothCompactKernel K (r + 1)) (d : KPLinearIndex K r → ℝ) (t : ℝ)
      (i : KPSphericalCuspidalFamily n r e V)
      (W : V → Type) [∀ p, AddCommGroup (W p)] [∀ p, Module ℂ (W p)]
      (π : ∀ p : V, Representation ℂ (M p.val) (W p))
      (U : V → Type) [∀ p, AddCommGroup (U p)] [∀ p, Module ℂ (U p)]
      (τ : ∀ p, Representation ℂ (B p) (U p)),
    (∀ p : V, IsCuspidalRealizationLocalComponent i.val.1 p.val
      ((π p).comp (Matrix.GeneralLinearGroup.map (e p.val).toRingHom)) ∧
      IsKPCharacterLift (kpFinitePlace_natCast_ne_zero p.val)
        (WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ p.val 0 hc ρ)
        (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ p.val) c (D p)
        (kpFinitePlaceCoefficientCharacter hζ p.val ε hε) (τ p) (π p)) →
    ∀ ht : ∀ p, IsAdmissible (τ p),
    let S : KPLinearIndex K r := ⟨i.val.1, i.property.2.2.1⟩
    kpLinearRestrictedWeight V g (kpLinearCompletionTests e he V f) d t (kpLinearClass S) =
      (if d S = t then ∏ p, Character.distribution (μ p) (τ p) (ht p) (ft p) else 0) *
        operatorTrace (kpLinearInfiniteOperator S g) := by
  let : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
  have : ∀ p, IsTopologicalGroup (B p) := fun p => (D p).isTopologicalGroup
  have : ∀ p, T2Space (B p) := fun p => (D p).t2Space
  have : ∀ p, LocallyCompactSpace (B p) := fun p => (D p).locallyCompactSpace
  have : ∀ p, TotallyDisconnectedSpace (B p) := fun p => (D p).totallyDisconnectedSpace
  let : ∀ p, MeasurableSpace (B p) := fun _ => borel _
  have : ∀ p, BorelSpace (B p) := fun _ => ⟨rfl⟩
  intro μ _ ft f hf g d t i W _ _ π U _ _ τ h ht S
  have hπ : ∀ p, IsAdmissible (π p) := fun p => (h p).2.2.2.2.choose_spec.choose
  rw [kpLinearRestrictedWeight_completion S e he V g f d t i.property.2.1 i.property.1 W π hπ
    (fun p => (h p).2.2.2.1) (fun p => (h p).1)]
  congr 2
  apply Finset.prod_congr rfl
  intro p _
  exact (hf p (h p).2 (ht p) (hπ p)).symm

omit [CompactSpace (AdeleQuotient K)] in
include hcoeff in
/-- Regular covering tests have matching linear tests simultaneously at all
places in the displayed set. The choices precede the spectral indices. -/
theorem kpLinearRegularTests (hr : 0 < r) (h1 : KPMezoAssumptionOne n (r + 1) c) :
    letI : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
    letI : ∀ p, MeasurableSpace (B p) := fun _ => borel _
    ∀ (μ : ∀ p, Measure (B p)) [∀ p, (μ p).IsHaarMeasure] (ft : ∀ p, SchwartzBruhat (B p)),
    (∀ p y, ft p y ≠ 0 → IsRegularSemisimple (projection (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ) y)) →
    ∃ f : ∀ p : V, SchwartzBruhat (M p.val), ∀ p, KPLinearTraceTransfer e he (D p) ε hε (μ p) (ft p) (f p) := by
  let : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
  let : ∀ p, MeasurableSpace (B p) := fun _ => borel _
  intro μ _ ft hft
  exact Classical.axiomOfChoice fun p =>
    kpLinearTraceTransfer_regular e he hcoeff hr h1 (D p) ε hε (μ p) (ft p) (hft p)

end Langlands.KazhdanPatterson
