import Langlands.Covering.KazhdanPatterson.KPLinearMatchedWeight
import Langlands.Covering.KazhdanPatterson.KPLinearRestrictedWord

/-! # Common archimedean factors and labels for the two spectra -/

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

open HarmonicAnalysis Classical
open NormalizedTwoCocycle.Extension (projection)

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
variable (V : Finset (Global.FinitePlace K))
  (D : ∀ p : V, LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ)))
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option hygiene false in
local notation "B" => fun p : V => (kpFinitePlaceTwistedCocycle hζ p.val c hc ρ).Extension

open Langlands.TraceFormula.ArchimedeanUnitary
attribute [local instance] kpLinearFactorsCuspidalComplete
private local instance (p : Global.FinitePlace K) : TotallyDisconnectedSpace
    (PlaceGroupPoints K (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1))
      (CommRingCat.of K)) (.inr p)) := GeneralLinearLocalChart.totallyDisconnectedSpace K r p

private local instance : MeasurableSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace K (r + 1)
private local instance : BorelSpace (InfiniteAdelicGL K (r + 1)) :=
  ArchimedeanGL.borelMeasurableSpace_borelSpace K (r + 1)

variable {X : Type}
set_option hygiene false in
local notation "I" => KPSphericalCuspidalFamily n r e V
set_option hygiene false in
local notation "Test" => SmoothCompactKernel K (r + 1)
set_option hygiene false in
local notation "Arch" => InfiniteAdelicGL K (r + 1)

variable {e V} in
/-- The linear index determined by a member of the simultaneous family. -/
def KPSphericalCuspidalFamily.linearIndex (i : I) : KPLinearIndex K r :=
  ⟨i.val.1, i.property.2.2.1⟩

/-- Use the same linear label whenever the underlying realization agrees. -/
def kpJoinedLabels (d : KPLinearIndex K r → ℝ) (δ : X → ℝ) : I ⊕ X → ℝ :=
  Sum.elim (fun i => d i.linearIndex) δ

omit [NeZero n] in
/-- Join the given covering data at infinity to the canonical linear factors,
retaining the two traces for every test. -/
theorem kpJoinInfiniteFactors (n r : ℕ)
    (Y : X → Type) [∀ x, NormedAddCommGroup (Y x)] [∀ x, InnerProductSpace ℂ (Y x)]
    [∀ x, CompleteSpace (Y x)]
    (ρX : ∀ x, Arch →* (Y x →L[ℂ] Y x)) (A : ∀ x, Test → (Y x →L[ℂ] Y x))
    (hirr : ∀ x, IsIrreducibleUnitaryRepresentation (ρX x))
    (hint : ∀ x g, IsIntegratedOperator (leftHaarMeasure K (r+1)) (ρX x) g (A x g)) :
    ∃ (H : I ⊕ X → Type) (_ : ∀ k, NormedAddCommGroup (H k))
      (_ : ∀ k, InnerProductSpace ℂ (H k)) (_ : ∀ k, CompleteSpace (H k))
      (σ : ∀ k, Arch →* (H k →L[ℂ] H k)) (R : ∀ k, Test → (H k →L[ℂ] H k)),
      (∀ k, IsIrreducibleUnitaryRepresentation (σ k)) ∧
      (∀ k g, IsIntegratedOperator (leftHaarMeasure K (r+1)) (σ k) g (R k g)) ∧
      (∀ i g, operatorTrace (R (.inl i) g) = operatorTrace (kpLinearInfiniteOperator i.linearIndex g)) ∧
      (∀ x g, operatorTrace (R (.inr x) g) = operatorTrace (A x g)) := by
  let H : I ⊕ X → Type := Sum.elim (fun i => (kpLinearFactors i.linearIndex).H) Y
  let : ∀ k, NormedAddCommGroup (H k) := by
    rintro (i | x)
    · exact (inferInstance : NormedAddCommGroup (kpLinearFactors i.linearIndex).H)
    · exact (inferInstance : NormedAddCommGroup (Y x))
  let : ∀ k, InnerProductSpace ℂ (H k) := by
    rintro (i | x)
    · exact (inferInstance : InnerProductSpace ℂ (kpLinearFactors i.linearIndex).H)
    · exact (inferInstance : InnerProductSpace ℂ (Y x))
  let : ∀ k, CompleteSpace (H k) := by
    rintro (i | x)
    · exact (inferInstance : CompleteSpace (kpLinearFactors i.linearIndex).H)
    · exact (inferInstance : CompleteSpace (Y x))
  let σ : ∀ k, Arch →* (H k →L[ℂ] H k) := by
    rintro (i | x)
    · exact kpLinearInfiniteRepresentation i.linearIndex
    · exact ρX x
  let R : ∀ k, Test → (H k →L[ℂ] H k) := by
    rintro (i | x)
    · exact kpLinearInfiniteOperator i.linearIndex
    · exact A x
  refine ⟨H, inferInstance, inferInstance, inferInstance, σ, R, ?_, ?_, fun _ _ => rfl, fun _ _ => rfl⟩
  · rintro (i | x)
    · exact kpLinearInfiniteRepresentation_irreducible i.linearIndex
    · exact hirr x
  · rintro (i | x) g
    · exact kpLinearInfiniteOperator_integrated i.linearIndex g
    · exact hint x g

set_option Elab.async false in
/-- The linear coefficient prescription on the disjoint union of indices. -/
theorem kpLinearMatchedWeight_joined
    {H : I ⊕ X → Type} [∀ k, NormedAddCommGroup (H k)] [∀ k, InnerProductSpace ℂ (H k)]
    [∀ k, CompleteSpace (H k)] {R : ∀ k, Test → (H k →L[ℂ] H k)}
    (hR : ∀ i g, operatorTrace (R (.inl i) g) = operatorTrace (kpLinearInfiniteOperator i.linearIndex g))
    (d : KPLinearIndex K r → ℝ) (δ : X → ℝ) :
    letI : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
    let _tg : ∀ p, IsTopologicalGroup (B p) := fun p => (D p).isTopologicalGroup
    let _t₂ : ∀ p, T2Space (B p) := fun p => (D p).t2Space
    let _lc : ∀ p, LocallyCompactSpace (B p) := fun p => (D p).locallyCompactSpace
    let _td : ∀ p, TotallyDisconnectedSpace (B p) := fun p => (D p).totallyDisconnectedSpace
    letI : ∀ p, MeasurableSpace (B p) := fun _ => borel _
    haveI : ∀ p, BorelSpace (B p) := fun _ => ⟨rfl⟩
    ∀ {μ : ∀ p, Measure (B p)} [∀ p, (μ p).IsHaarMeasure] {ft : ∀ p, SchwartzBruhat (B p)}
      {f : ∀ p : V, SchwartzBruhat (M p.val)}, KPLinearMatchedWeight e he V D ε hε μ ft f →
    ∀ (t : ℝ) (g : Test) (i : I)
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
    kpLinearRestrictedWeight V g (kpLinearCompletionTests e he V f) d t i.cusp =
      (if kpJoinedLabels e V (n := n) d δ (.inl i) = t then
        ∏ p, Character.distribution (μ p) (τ p) (ht p) (ft p) else 0) * operatorTrace (R (.inl i) g) := by
  let : ∀ p, TopologicalSpace (B p) := fun p => (D p).topology
  intro tg t₂ lc td
  let : ∀ p, MeasurableSpace (B p) := fun _ => borel _
  have : ∀ p, BorelSpace (B p) := fun _ => ⟨rfl⟩
  intro μ _ ft f hf t g i W _ _ π U _ _ τ h ht
  have heq := hf g d t i W π U τ h ht
  exact heq.trans (congrArg (_ * ·) (hR i g).symm)

end Langlands.KazhdanPatterson
