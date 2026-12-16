import Langlands.Covering.KazhdanPatterson.KPFixedCentreCombinedRay
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSliceDescent

/-! # Combined comparison from comparisons on large finite sets -/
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

set_option maxHeartbeats 6500000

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

/-- Compare on all sufficiently large finite sets. The outside lift
condition omits both the selected set and the moving place. -/
def HasLargeRayComparison (D : ∀ v : P, LocalSplitData (projection (σ v))) :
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
  exact ∀ᶠ Y : Finset P in atTop, ∃ᶠ w in cofinite, ∃ W : OpenSubgroup (G w),
    ∀ (J : OpenSubgroup (G w)) (hJ : IsCompact (J : Set (G w))), J ≤ W →
      IsIwahoriContraction J (kpParabolicTriple (σ w) (D w) (kpFinitePlace_natCast_ne_zero w) B).U
        (leviPreimage B (σ w)) (kpOppositeParabolicTriple (σ w) (D w) (kpFinitePlace_natCast_ne_zero w) B).U (g₀ w) →
      let tr := fun i k => Character.distribution (μ w) (π i w) (hp i w) (kpContractingTest (μ w) J hJ (g₀ w) k)
      let out := fun i => ∀ v ∉ insert w Y, lift v i
      let A : Option F → Prop := fun i => ∀ j, i = some j → out j
      let R := fun v => if v ∈ aux then kpEllipticPowerLocus (σ v) else kpRegularPowerLocus (σ v)
      HasKPRaySlice μ π hp tr A R Y

/-- At every additional place the indicator of the source type imposes
exactly the lift condition. Thus one can enlarge the free set before
establishing the comparison. -/
theorem combined_of_large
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
    C.HasLargeRayComparison e S a b D hν F π μ hp →
    C.HasCombinedRayComparison e S a b D hν F π μ hp := by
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
  intro μ haar hp H T _
  let aux : Finset P := {a,b}
  let R := fun v => if v ∈ aux then kpEllipticPowerLocus (σ v) else kpRegularPowerLocus (σ v)
  have hj (i : F) (v : P) : C.HasFixedCentreComponent v (D v) Ω
      (v = a ∨ v = b ∨ L v ν hν S i.val) (FixedCentreOrdinaryCondition v e S a b)
      hν i.val (π (some i) v) := hπ (some i) v
  have h0 (v : P) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
      C.IsFixedCentreTarget v e S (D v) Ω (π none v) τ := hπ none v
  have hi (i : Option F) (v : P) : (π i v).IsIrreducible := by
    cases i with
    | none =>
      obtain ⟨_, _, _, _, ht⟩ := h0 v
      exact ht.2.2.1
    | some j => exact (hj j v).2.1
  have he (j : F) (v : P) : L v ν hν S j.val ↔ Nonempty ((π (some j) v).Equiv (π none v)) := by
    obtain ⟨_, _, _, τ, ht⟩ := h0 v
    unfold IsNearSpectrum at hF
    exact C.globalLift_iff_target_equiv v e S (D v) Ω (π none v) τ ht (π (some j) v)
      (hF.1 j.val j.property).2.1 (hj j v).1 (hj j v).2.1 (hj j v).2.2.1
  obtain ⟨Y, hY, hTY⟩ := (H.and (eventually_ge_atTop (T ∪ aux))).exists
  have hb (v : P) (_ : v ∈ Y) (hv : v ∉ T ∪ aux) :
      HasKPSlicedPrescription (μ v) (fun i => π i v) (fun i => hp i v) (R v)
        (fun i => if Nonempty ((π i v).Equiv (π none v)) then 1 else 0) := by
    have hn : v ∉ aux := fun h => hv (Finset.mem_union_right _ h)
    rw [show R v = kpRegularPowerLocus (σ v) from ite_eq_right hn]
    exact HasKPSlicedPrescription.indicator_of_interpolation _ _ _ (fun i => hi i v) none
      (C.near_free_interpolation e S a b Ω D hν F π hπ μ hp v)
  have hout : ∀ᶠ w in cofinite, w ∉ Y := Y.finite_toSet.compl_mem_cofinite
  apply (hY.and_eventually hout).mono
  rintro w ⟨⟨W, hW⟩, hw⟩
  refine ⟨W, fun J hJ hle hc => ?_⟩
  let A' : Option F → Prop := fun i => ∀ j, i = some j →
    ∀ v, v ∉ T → v ∉ aux → v ≠ w → L v ν hν S j.val
  refine (hW J hJ hle hc).restrict (A' := A') hTY ?_ hb
  rintro (_ | j)
  · exact ⟨fun _ => ⟨by simp, fun _ _ _ => ⟨Representation.Equiv.refl _⟩⟩, fun _ => by simp [A']⟩
  · constructor
    · intro h
      refine ⟨?_, ?_⟩
      · intro i hij v hv
        have hn : v ∉ Y := fun h => hv (Finset.mem_insert_of_mem h)
        exact h i hij v (fun ht => hn (hTY (Finset.mem_union_left _ ht)))
          (fun ha => hn (hTY (Finset.mem_union_right _ ha)))
          (fun heq => hv (Finset.mem_insert.mpr (.inl heq)))
      · intro v hv hn
        exact (he j v).mp (h j rfl v (fun ht => hn (Finset.mem_union_left _ ht))
          (fun ha => hn (Finset.mem_union_right _ ha)) (fun heq => hw (heq ▸ hv)))
    · rintro ⟨h, hh⟩ i hij v ht ha hn
      cases hij
      by_cases hv : v ∈ Y
      · exact (he j v).mpr (hh v hv (by simp [ht, ha]))
      · exact h j rfl v (by simp [hn, hv])

end KPTraceCoverData
end Langlands.KazhdanPatterson
