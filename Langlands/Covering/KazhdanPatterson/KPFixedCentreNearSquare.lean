import Langlands.Covering.KazhdanPatterson.KPFixedCentreSquareRay
import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearAuxiliary

/-! # Square classes and the near spectrum -/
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

/-- Signed moments at the free and auxiliary places. Finiteness of the
slices is only required inside each individual square class. -/
def HasNearSquareMoments (D : ∀ v : P, LocalSplitData (projection (σ v))) :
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
      let A : Option F → Prop := fun i => ∀ j, i = some j → out j
      let R := fun v => if v ∈ aux then kpEllipticPowerLocus (σ v) else kpRegularPowerLocus (σ v)
      ∃ (X : Type) (q : Option F → X → ℂ),
        HasKPSquareRayMoments (fun v : ↥(T ∪ aux) => μ v.val) (fun i (v : ↥(T ∪ aux)) => π i v.val)
          (fun i v => hp i v.val) tr A (fun v => R v.val) q ∧
        ∀ j, HasKPFiniteSlices (fun v : ↥(T ∪ aux) => μ v.val) (fun i (v : ↥(T ∪ aux)) => π i v.val)
          (fun i v => hp i v.val) tr (fun i => A i ∧ q i = q j)

/-- Use the source square class for the principal row and the competitor's
own square class for each missing term. -/
theorem nearRay_of_squareMoments (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hs : ∀ v ∈ ({a,b} : Finset P), HasKPAuxiliaryDiscreteSeries v (e v) S)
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
    C.HasNearSquareMoments e S a b D hν F π μ hp →
    C.HasNearRayComparison e S a b D hν F π μ hp := by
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
  intro μ haar hp H T hT
  let aux : Finset P := {a,b}
  let R := fun v => if v ∈ aux then kpEllipticPowerLocus (σ v) else kpRegularPowerLocus (σ v)
  have hf (v : P) (hv : v ∈ T) (f : SchwartzBruhat (G v)) :
      HasKPSlicedPrescription (μ v) (fun i => π i v) (fun i => hp i v) (R v)
        (fun i => Character.distribution (μ v) (π i v) (hp i v) f) := by
    have hn : v ∉ aux := Finset.disjoint_left.mp hT hv
    rw [show R v = kpRegularPowerLocus (σ v) from ite_eq_right hn]
    exact HasKPSlicedPrescription.free _ _ _ f fun s =>
      C.near_free_interpolation e S a b Ω D hν F π hπ μ hp v s f
  have hb (t : Option F) (v : P) (hv : v ∈ aux) :
      HasKPSlicedPrescription (μ v) (fun i => π i v) (fun i => hp i v) (R v)
        (fun i => if Nonempty ((π i v).Equiv (π t v)) then 1 else 0) := by
    rw [show R v = kpEllipticPowerLocus (σ v) from ite_eq_left hv]
    exact C.near_auxiliary_prescription e S a b Ω hu D hν F π hπ μ hp v
      (by simpa [aux] using hv) (hs v hv) t
  have hj (i : F) (v : P) : C.HasFixedCentreComponent v (D v) Ω
      (v = a ∨ v = b ∨ L v ν hν S i.val) (FixedCentreOrdinaryCondition v e S a b)
      hν i.val (π (some i) v) := hπ (some i) v
  have h0 (v : P) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
      C.IsFixedCentreTarget v e S (D v) Ω (π none v) τ := hπ none v
  apply (H T hT).mono
  rintro w ⟨W, hW⟩
  refine ⟨W, fun J hJ hle hc => ?_⟩
  obtain ⟨X, q, hm, hfin⟩ := hW J hJ hle hc
  have rows (t : Option F) := HasKPRestrictedRayComparison.rows μ π hp (R := R)
    hT (hm.restricted t) (hfin t) hf t (hb t)
  refine ⟨_, rows none, ⟨by simp, fun _ _ => ⟨Representation.Equiv.refl _⟩⟩, ?_, ?_⟩
  · intro j hj' v hv
    obtain ⟨W₀, _, _, τ, ht⟩ := h0 v
    unfold IsNearSpectrum at hF
    exact (C.globalLift_iff_target_equiv v e S (D v) Ω (π none v) τ ht (π (some j) v)
      (hF.1 j.val j.property).2.1 (hj j v).1 (hj j v).2.1 (hj j v).2.2.1).mpr (hj'.2 v hv)
  · intro j hout hmiss
    have ha : ∀ i, some j = some i → ∀ v, v ∉ T → v ∉ aux → v ≠ w → L v ν hν S i.val := by
      rintro i he
      cases he
      exact hout
    refine ⟨_, rows (some j), ?_, ⟨ha, rfl⟩, fun _ _ => ⟨Representation.Equiv.refl _⟩⟩
    intro h
    apply hmiss
    exact ⟨⟨ha, h.1.2.symm⟩, fun v hv => (h.2 v hv).map fun e => e.symm⟩

end KPTraceCoverData
end Langlands.KazhdanPatterson
