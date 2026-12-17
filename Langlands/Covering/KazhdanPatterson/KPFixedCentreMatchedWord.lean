import Langlands.Covering.KazhdanPatterson.KPFixedCentreFullWord
import Langlands.Covering.KazhdanPatterson.KPFixedCentreOrbitalStarFactors

/-! # Matching full adelic factors after insertion of a Hecke word -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory MeasureTheory.Measure Langlands.HarmonicAnalysis Langlands.Hecke
open Langlands.Hecke.HeckeAlgebra Langlands.Hecke.TestFunction Filter Function Set
open scoped Classical Pointwise
namespace KPTraceCoverData
open GeneralLinear KTheory NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (inl)
open Global Automorphic CompletionPadic Correspondence Unramified KPSphericalCuspidalFamily
attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  CuspidalSpectralPresentation.associatedSpectrumLocalTopology
  CuspidalSpectralPresentation.associatedSpectrumLocalTopologicalGroup
  CuspidalSpectralPresentation.associatedSpectrumLocalMeasurableSpace
  CuspidalSpectralPresentation.associatedSpectrumLocalBorelSpace

variable {K : Type} [Field K] [NumberField K] {n r : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {c : ℤ} (C : KPTraceCoverData hζ (r+1) c)
  (v : Global.FinitePlace K)
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion
local notation "G" => GeneralLinear (r+1) F
local notation "I" => GeneralLinearGroup.integralSubgroup (Fin (r+1)) (FML.ringOfIntegers F)
local notation "σ" => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
local notation "j" => C.traceLocalEquiv v
local notation "B" => (C.datum.localCocycle (.inl v)).Extension
local notation "Z" => (Subgroup.center (σ).Extension).subtype
local notation "ε" => kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
local notation "A" => kpFinitePlace_rootsOfUnity_pow (n := n) v
local notation "L" => Fin (r+2) × Bool

/-- Spherical unit factors for compatible local characters, in the coordinates
of the adelic test. -/
def IsTameUnitPair (f : G → ℂ) (u : B → ℂ) : Prop :=
  ∃ hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
  ∃ (χ : Fˣ →* ℂˣ) (η : Subgroup.center (σ).Extension →* ℂˣ),
    (∀ a, η ⟨inl σ a, (σ).inl_mem_center a⟩ = (ε).val a) ∧
    (∀ z : Subgroup.center (σ).Extension, z.val ∈ (C.tameSplit v hv).lift.range → η z = 1) ∧
    (∀ z : Fˣ, η ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n A z⟩ = χ z) ∧
    IsSphericalCosetFunction I scalar χ 1 1 f ∧
    IsSphericalCosetFunction (C.tameSplit v hv).lift.range Z η 1 1 (u ∘ j)

theorem IsTameUnitPair.word {f : G → ℂ} {u : B → ℂ} (h : C.IsTameUnitPair v f u)
    {T : List L → (B → ℂ) → B → ℂ} (hT : C.IsTameWordOperator v T)
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (l : List L) :
    kpTraceFiniteMatch C v (linearWordFactor v l f) (T l u) := by
  obtain ⟨hv,χ,η,hε,hunr,hp,hf,hu⟩ := h
  exact IsTameWordOperator.match_of_transfer C v hv hT χ η hε hunr hp ho hr hf hu l

variable {V Y : Finset (Global.FinitePlace K)}
local notation "W" => {w // w ∉ V}
local notation "P" => KTheory.NumberFieldPlace K
local notation "i" => (⟨fun w : W => Sum.inl w.val, Sum.inl_injective.comp Subtype.val_injective⟩ : W ↪ P)
local notation "X" => fun t => GeneralLinear (r+1) (KTheory.placeCompletion K t)
local notation "M" => fun t => (C.datum.localCocycle t).Extension

/-- Two sufficient hypotheses for the comparison at infinity. -/
inductive InfiniteMatchKind
  | pointwise
  | orbital

/-- Choose equality of weighted functions or equality of weighted orbital integrals. -/
def MatchesAtInfinity (kind : InfiniteMatchKind)
    (f : ∀ t : P, (X) t → ℂ) (u : ∀ t : P, (M) t → ℂ) : Prop :=
  match kind with
  | .pointwise => C.HasInfiniteStarMatching f u
  | .orbital => C.HasOrbitalInfiniteStarMatching f u

theorem MatchesAtInfinity.orbital {kind : InfiniteMatchKind}
    {f : ∀ t : P, (X) t → ℂ} {u : ∀ t : P, (M) t → ℂ}
    (h : C.MatchesAtInfinity kind f u) : C.HasOrbitalInfiniteStarMatching f u := by
  cases kind with
  | pointwise => exact HasPointwiseInfiniteStarMatching.orbital C h
  | orbital => exact h

/-- Finite substitutions leave the chosen matching condition unchanged. -/
theorem MatchesAtInfinity.congr {kind : InfiniteMatchKind}
    {f g : ∀ t : P, (X) t → ℂ} {u y : ∀ t : P, (M) t → ℂ}
    (h : C.MatchesAtInfinity kind f u)
    (he : ∀ v, g (.inr v) = f (.inr v) ∧ y (.inr v) = u (.inr v)) :
    C.MatchesAtInfinity kind g y := by
  cases kind with
  | pointwise =>
    intro x hx
    obtain ⟨s,hs,hm⟩ := h x hx
    refine ⟨s,hs,fun v => ?_⟩
    dsimp only
    rw [(he v).1,(he v).2]
    exact hm v
  | orbital =>
    intro x hx
    obtain ⟨s,hs,hm⟩ := h x hx
    refine ⟨s,hs,fun v => ?_⟩
    rw [(he v).1,(he v).2]
    exact hm v

/-- Matching at the distinguished finite places, the remaining finite places
and infinity as required by the comparison of finite geometric expansions. -/
def HasMatchingFactors (Y : Finset (Global.FinitePlace K))
    (f : ∀ t : P, (X) t → ℂ) (u : ∀ t : P, (M) t → ℂ)
    (kind : InfiniteMatchKind := .pointwise) : Prop :=
  C.HasFiniteMatching Y (fun w => f (.inl w)) (fun w => u (.inl w) ∘ C.traceLocalEquiv w) ∧
    C.MatchesAtInfinity kind f u

variable {f : ∀ t : KTheory.NumberFieldPlace K, GeneralLinear (r+1) (KTheory.placeCompletion K t) → ℂ}
  {u : ∀ t, (C.datum.localCocycle t).Extension → ℂ}
  {T : ∀ w : {w // w ∉ V}, List (Fin (r+2) × Bool) →
    ((C.datum.localCocycle (.inl w.val)).Extension → ℂ) → (C.datum.localCocycle (.inl w.val)).Extension → ℂ}

/-- Insert precisely the subwords at the places occurring in the word. -/
def coverWordInsert (T : ∀ w : W, List L → ((M) (i w) → ℂ) → (M) (i w) → ℂ)
    (l : List (W × L)) (u : ∀ t : P, (M) t → ℂ) : ∀ t : P, (M) t → ℂ :=
  kpReplaceFactors i (l.map Prod.fst).toFinset u (fun w => T w (kpWordAt w l) (u (i w)))

/-- Keep all pointwise conditions inside the exceptional set and use spherical
orbital transfer just at the places occurring in the word. -/
theorem HasMatchingFactors.word {kind : InfiniteMatchKind}
    (hm : C.HasMatchingFactors Y f u kind) (hY : Y ⊆ V)
    (h : ∀ w : W, C.IsTameUnitPair w.val (f (i w)) (u (i w)))
    (hT : ∀ w : W, C.IsTameWordOperator w.val (T w))
    (ho : KPSphericalOrbitalTransferStatement) (hr : 2 ≤ r+1) (l : List (W × L)) :
    C.HasMatchingFactors Y (kpTraceLinearInsert l f) (C.coverWordInsert T l u) kind := by
  let S := (l.map Prod.fst).toFinset
  have hs : ∀ z ∈ l, z.1 ∈ S := fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩)
  rw [linearInsert_eq_replaceFactors l S hs]
  unfold coverWordInsert
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro w hw
    have ha : Sum.inl w ∉ S.map i := by
      rintro hmem
      obtain ⟨a,_,ha⟩ := Finset.mem_map.mp hmem
      exact a.property ((Sum.inl.inj ha).symm ▸ hY hw)
    dsimp only
    erw [kpReplaceFactors.away i S _ _ ha, kpReplaceFactors.away i S _ _ ha]
    exact hm.1.1 w hw
  · intro w hw
    by_cases ha : Sum.inl w ∈ S.map i
    · obtain ⟨a,haS,he⟩ := Finset.mem_map.mp ha
      obtain rfl : a.val = w := Sum.inl.inj he
      dsimp only
      erw [kpReplaceFactors.at_place i S _ _ haS, kpReplaceFactors.at_place i S _ _ haS]
      exact IsTameUnitPair.word C a.val (h a) (hT a) ho hr _
    dsimp only
    erw [kpReplaceFactors.away i S _ _ ha, kpReplaceFactors.away i S _ _ ha]
    exact hm.1.2 w hw
  · apply MatchesAtInfinity.congr C hm.2
    intro w
    have ha : Sum.inr w ∉ S.map i := by
      intro hw
      obtain ⟨_,_,heq⟩ := Finset.mem_map.mp hw
      cases heq
    exact ⟨kpReplaceFactors.away i S _ _ ha, kpReplaceFactors.away i S _ _ ha⟩

/-- The linear factors of an inserted word are again restricted tests. -/
theorem restricted_linearInsert {U : ∀ t : P, Subgroup ((X) t)}
    {ω : ∀ t : P, Subgroup.center ((X) t) →* ℂˣ} (hf : IsKPRestrictedTest U ω f)
    (l : List (W × L)) : IsKPRestrictedTest U ω (kpTraceLinearInsert l f) := by
  let S := (l.map Prod.fst).toFinset
  rw [linearInsert_eq_replaceFactors l S (fun z hz => List.mem_toFinset.mpr (List.mem_map.mpr ⟨z,hz,rfl⟩))]
  exact IsKPRestrictedTest.replaceFactors i S f _ hf (fun w _ => linearWordFactor_full w.val (hf.full (i w)) _)

/-- The covered factors of an inserted word are again restricted tests. -/
theorem restricted_coverWordInsert {U : ∀ t : P, Subgroup ((M) t)}
    {η : ∀ t : P, Subgroup.center ((M) t) →* ℂˣ}
    (hT : ∀ w : W, C.IsTameWordOperator w.val (T w)) (l : List (W × L)) :
    letI := C.topology
    IsKPRestrictedTest U η u → IsKPRestrictedTest U η (C.coverWordInsert T l u) := by
  let := C.topology
  intro hu
  exact IsKPRestrictedTest.replaceFactors i _ u _ hu (fun w _ =>
    IsTameWordOperator.full C w.val (hT w) _ (hu.full (i w)))

end KPTraceCoverData
end Langlands.KazhdanPatterson
