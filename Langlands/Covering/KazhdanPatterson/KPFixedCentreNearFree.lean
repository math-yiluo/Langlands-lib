import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTest
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearRay
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFiniteSlices

/-! # Restricting the free places to regular powers -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Jacquet Filter MeasureTheory HarmonicAnalysis Langlands.Global NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Automorphic
open NormalizedTwoCocycle.Extension (projection)
open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

open scoped Classical
namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c)

set_option maxHeartbeats 3200000

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r') (a b : HeightOneSpectrum (𝓞 K))
set_option hygiene false in
local notation "L" => fun w => IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e
local notation "P" => HeightOneSpectrum (𝓞 K)
set_option hygiene false in
local notation "G" => fun v => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension

variable (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
local notation "B" => BlockShape.singletons (r' + 1)
set_option hygiene false in
local notation "σ" => fun v => kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ
set_option hygiene false in
local notation "g₀" => fun v => coverBlockScalarPower B (σ v) n (kpRayScalar B)

/-- The near models at any given place interpolate arbitrary traces on
finite subfamilies by tests supported above regular powers. -/
theorem near_free_interpolation
    (D : ∀ v : HeightOneSpectrum (𝓞 K),
    LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → P → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
      (∀ (i : Option F) (v : P), C.IsNearModel e S a b Ω D hν F i v (π i v)) →
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure] (hp : ∀ i v, IsAdmissible (π i v)),
    ∀ (v : P) (s : Finset (Option F)) (f : SchwartzBruhat (G v)),
      ∃ g : SchwartzBruhat (G v), Function.support g ⊆ kpRegularPowerLocus (σ v) ∧
        ∀ i ∈ s, Character.distribution (μ v) (π i v) (hp i v) g =
          Character.distribution (μ v) (π i v) (hp i v) f := by
  let := C.topology
  intro ν hν F U g m π hπ
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  intro μ haar hp
  have hj (i : F) (v : P) : C.HasFixedCentreComponent v (D v) Ω
      (v = a ∨ v = b ∨ L v ν hν S i.val) (FixedCentreOrdinaryCondition v e S a b)
      hν i.val (π (some i) v) := hπ (some i) v
  have h0 (v : P) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
      C.IsFixedCentreTarget v e S (D v) Ω (π none v) τ := hπ none v
  intro v s f
  obtain ⟨W₀, _, _, τ, ht⟩ := h0 v
  have : CharZero (HeightOneSpectrum.adicAbv K v).Completion :=
    charZero_of_injective_algebraMap (algebraMap K _).injective
  obtain ⟨φ, hφ, htr⟩ := @exists_kpFreePowerTest (HeightOneSpectrum.adicAbv K v).Completion _ _ _ _ _ (r' + 1) n _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)
    (Or.inr rfl) (Nat.succ_pos r') c (C.hc (.inl v)) (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (D v) (μ v) (haar v) (kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property)
    (kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω) s _ (fun i => U i.val v) _ _
    (fun i : s => π i.val v) (fun i => hp i.val v)
    (by rintro ⟨(_|j), _⟩
        · exact ht.2.2.1
        · exact (hj j v).2.1)
    (by rintro ⟨(_|j), _⟩
        · exact ht.2.2.2.1
        · exact (hj j v).2.2.2.2.2.1)
    (by rintro ⟨(_|j), _⟩
        · exact ht.2.1
        · exact (hj j v).2.2.2.2.1) f
  exact ⟨φ, hφ, fun i hi => htr ⟨i, hi⟩⟩

/-- On each selected auxiliary row require finite local slices and the
normalized comparison only for tests over regular powers at the free places. -/
def HasNearPowerComparison (D : ∀ v : P, LocalSplitData (projection (σ v))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → P → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure] (_ : ∀ i v, IsAdmissible (π i v)), Prop := by
  let := C.topology
  intro ν hν F U g m π
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  intro μ haar hp
  let aux : Finset P := {a,b}
  let lift := fun v (i : F) => L v ν hν S i.val
  exact ∀ T : Finset P, Disjoint T aux → ∃ᶠ w in cofinite, ∃ W : OpenSubgroup (G w),
    ∀ (J : OpenSubgroup (G w)) (hJ : IsCompact (J : Set (G w))), J ≤ W →
      IsIwahoriContraction J (kpParabolicTriple (σ w) (D w) (kpFinitePlace_natCast_ne_zero w) B).U
        (leviPreimage B (σ w)) (kpOppositeParabolicTriple (σ w) (D w) (kpFinitePlace_natCast_ne_zero w) B).U (g₀ w) →
      let tr := fun i k => Character.distribution (μ w) (π i w) (hp i w) (kpContractingTest (μ w) J hJ (g₀ w) k)
      let out := fun i => ∀ v, v ∉ T → v ∉ aux → v ≠ w → lift v i
      let row := fun A : Option F → Prop =>
        HasKPFiniteSlices (fun v : T => μ v.val) (fun i (v : T) => π i v.val)
          (fun i v => hp i v.val) tr A ∧
        HasKPRestrictedRayComparison (fun v : T => μ v.val) (fun i (v : T) => π i v.val)
          (fun i v => hp i v.val) tr A (fun v => kpRegularPowerLocus (σ v.val))
      ∃ A : Option F → Prop, row A ∧ A none ∧ (∀ i, A (some i) → ∀ v ∈ aux, lift v i) ∧
        ∀ i, out i → ¬ A (some i) → ∃ A' : Option F → Prop, row A' ∧ ¬ A' none ∧ A' (some i)

/-- Interpolate one place at a time in each selected row. -/
theorem nearRay_of_nearPower
    (D : ∀ v : HeightOneSpectrum (𝓞 K),
    LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → P → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
      (∀ (i : Option F) (v : P), C.IsNearModel e S a b Ω D hν F i v (π i v)) →
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
      exact (D v).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure] (hp : ∀ i v, IsAdmissible (π i v)),
    C.HasNearPowerComparison e S a b D hν F π μ hp →
    C.HasNearRayComparison e S a b D hν F π μ hp := by
  let := C.topology
  intro ν hν F U g m π hπ
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v).Completion (r' + 1)
    exact (D v).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  intro μ haar hp H T hT
  have hint := C.near_free_interpolation e S a b Ω D hν F π hπ μ hp
  apply (H T hT).mono
  rintro w ⟨W, hW⟩
  refine ⟨W, fun J hJ hle hc => ?_⟩
  obtain ⟨A, hA, h0, hl, hmiss⟩ := hW J hJ hle hc
  refine ⟨A, hA.2.extend hA.1 (fun v => hint v.val), h0, hl, ?_⟩
  intro i hi hn
  obtain ⟨A', hA', h0', hi'⟩ := hmiss i hi hn
  exact ⟨A', hA'.2.extend hA'.1 (fun v => hint v.val), h0', hi'⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
