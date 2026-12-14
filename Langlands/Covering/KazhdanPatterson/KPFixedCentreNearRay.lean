import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearJacquet
import Langlands.Covering.KazhdanPatterson.KPFixedCentreRayTail

/-! # Contracting double cosets for the near spectrum -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

/-- The extra place gives power sums of bounded length, with a nonempty
source multiset and the same length at each matching representation. -/
def HasKPBoundedRay {I : Type} (L : I → Prop) (tr : Option I → ℕ → ℂ) : Prop :=
  ∃ (z : Option I → Multiset ℂˣ) (d : ℕ), 0 < d ∧ (∀ i, (z i).card ≤ d) ∧
    (z none).card ≠ 0 ∧ (∀ i, L i → (z (some i)).card = (z none).card) ∧
    ∀ i k, 0 < k → tr i k = kpRayMoment z i k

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

/-- For almost every moving place there are arbitrarily small common levels
at which normalized double coset tests produce a bounded ray for all members. -/
theorem eventually_nearRay (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (D : ∀ v : HeightOneSpectrum (𝓞 K),
    LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → P → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
      C.IsNearSpectrum e S a b Ω hν F →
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
      ∀ᶠ v in cofinite, ∀ W : OpenSubgroup (G v),
        ∃ (J : OpenSubgroup (G v)) (hJ : IsCompact (J : Set (G v))), J ≤ W ∧
          IsIwahoriContraction J (kpParabolicTriple (σ v) (D v) (kpFinitePlace_natCast_ne_zero v) B).U
            (leviPreimage B (σ v)) (kpOppositeParabolicTriple (σ v) (D v) (kpFinitePlace_natCast_ne_zero v) B).U (g₀ v) ∧
          HasKPBoundedRay (fun i : F => L v ν hν S i.val) (fun i k =>
            Character.distribution (μ v) (π i v) (hp i v) (kpContractingTest (μ v) J hJ (g₀ v) k)) := by
  let := C.topology
  intro ν hν F U g m π hF hπ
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
  unfold IsNearSpectrum at hF
  have hj (i : F) (v : P) : C.HasFixedCentreComponent v (D v) Ω
      (v = a ∨ v = b ∨ L v ν hν S i.val) (FixedCentreOrdinaryCondition v e S a b)
      hν i.val (π (some i) v) := hπ (some i) v
  have h0 (v : P) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
      C.IsFixedCentreTarget v e S (D v) Ω (π none v) τ := hπ none v
  filter_upwards [C.eventually_nearSource_borel e S he a b Ω D hν F π hπ] with v hv
  intro W
  obtain ⟨W₀, _, _, τ, ht⟩ := h0 v
  have hi (i : Option F) : (π i v).IsIrreducible := by
    cases i with
    | none => exact ht.2.2.1
    | some j => exact (hj j v).2.1
  obtain ⟨J, hJ, t, z, hle, ht0, hcon, hn, ⟨d, hd, hz⟩, hcard, _, htr⟩ :=
    exists_kpCoverRay (σ v) (D v) (kpFinitePlace_natCast_ne_zero v) B
      (fun i => π i v) (μ v) W (fun i => hp i v) hi hv
  rw [ht0] at hcon htr
  refine ⟨J, hJ, hle, hcon, z, d, hd, hz, hn, ?_, htr⟩
  intro j hl
  apply hcard (some j)
  exact (C.globalLift_iff_target_equiv v e S (D v) Ω (π none v) τ ht (π (some j) v)
    (hF.1 j.val j.property).2.1 (hj j v).1 (hj j v).2.1 (hj j v).2.2.1).mp hl

/-- A comparison on sufficiently small contracting levels, for
infinitely many choices of the extra place for each free set. -/
def HasNearRayComparison (D : ∀ v : P, LocalSplitData (projection (σ v))) :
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
      let row := fun A : Option F → Prop => HasKPRayTailComparison tr A
        (fun v : T => μ v.val) (fun i (v : T) => π i v.val) (fun i v => hp i v.val)
      ∃ A : Option F → Prop, row A ∧ A none ∧ (∀ i, A (some i) → ∀ v ∈ aux, lift v i) ∧
        ∀ i, out i → ¬ A (some i) → ∃ A' : Option F → Prop, row A' ∧ ¬ A' none ∧ A' (some i)

set_option hygiene false in
local notation "E" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

set_option maxHeartbeats 5500000 in
/-- The two auxiliary places suffice for uniqueness in the prescribed sector
if the product identities hold for the normalized contracting tests. -/
theorem globalLift_of_nearRay (hr : 0 < r') (he : ∀ v, Continuous (e v) ∧ Continuous (e v).symm)
    (D : ∀ v : HeightOneSpectrum (𝓞 K),
    LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : Option F → P → Type}
      [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
      C.IsNearSpectrum e S a b Ω hν F →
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
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure],
      (∀ hπ : ∀ i v, IsAdmissible (π i v), C.HasNearRayComparison e S a b D hν F π μ hπ) →
      ∃ X, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X ∧
        HasKPCentralAction ν hν Ω X ∧ (∀ v, L v ν hν S X) ∧
        ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val Y →
          HasKPCentralAction ν hν Ω Y → (∀ᶠ v in cofinite, L v ν hν S Y) →
          E a ν hν Y → E b ν hν Y → Y = X := by
  let := C.topology
  intro ν hν F U g m π hF hπ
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
  intro μ haar hrow
  apply C.globalLift_of_nearSpectrum e S a b Ω D hν F π hF hπ μ
  intro hp T hT
  have hw := C.eventually_nearRay e S a b Ω he D hν F π hF hπ μ hp
  have hout : ∀ᶠ w in cofinite, w ∉ T := T.finite_toSet.compl_mem_cofinite
  have haux : ∀ᶠ w in cofinite, w ∉ ({a,b} : Finset P) :=
    ({a,b} : Finset P).finite_toSet.compl_mem_cofinite
  unfold HasNearRayComparison at hrow
  obtain ⟨w, ⟨W, hW⟩, hwt, hwa, hwr⟩ :=
    ((hrow hp T hT).and_eventually (hout.and (haux.and hw))).exists
  obtain ⟨J, hJ, hle, hc, z, d, hd, hz, hn, hmatch, htr⟩ := hwr W
  obtain ⟨A, ha, ha0, hA, hmiss⟩ := hW J hJ hle hc
  refine ⟨w, fun _ => 1, fun i => (z i).map (kpRayTuple r'), hwt, hwa, ?_,
    ⟨d, hd, ?_⟩, ?_, A, ha.regular z hr htr hd hz, ha0, hA, ?_⟩
  · simpa only [Multiset.card_map] using hn
  · intro i
    simpa only [Multiset.card_map] using hz i
  · intro i hi
    simpa only [Multiset.card_map] using hmatch i hi
  · intro i hi hno
    obtain ⟨A', ha', hno', hi'⟩ := hmiss i hi hno
    exact ⟨A', ha'.regular z hr htr hd hz, hno', hi'⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
