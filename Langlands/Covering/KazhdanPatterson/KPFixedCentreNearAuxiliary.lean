import Langlands.Covering.KazhdanPatterson.KPFixedCentreNearFree
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSlicedRows
import Langlands.Covering.KazhdanPatterson.KPFixedCentreEllipticPair

/-! # Auxiliary elliptic tests on the near spectrum -/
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

open JacquetLanglands

/-- An auxiliary ordinary component admits an irreducible essentially
square-integrable model. -/
def HasKPAuxiliaryDiscreteSeries (v : P) (e : FiniteCompletion K v ≃+*
    (HeightOneSpectrum.adicAbv K v).Completion) (S : CuspidalOperatorRealization K r') : Prop :=
  ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
    (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
    IsCuspidalRealizationLocalComponent S v
      (MonoidHom.comp τ (Matrix.GeneralLinearGroup.map e.toRingHom)) ∧
    τ.IsIrreducible ∧ IsEssentiallySquareIntegrable τ

/-- For each near model, its type at either auxiliary place has an
indicator prescription by covered tests over regular elliptic powers. -/
theorem near_auxiliary_prescription (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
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
    ∀ v : P, (v = a ∨ v = b) → HasKPAuxiliaryDiscreteSeries v (e v) S → ∀ t : Option F,
      HasKPSlicedPrescription (μ v) (fun i => π i v) (fun i => hp i v) (kpEllipticPowerLocus (σ v))
        (fun i => if Nonempty ((π i v).Equiv (π t v)) then 1 else 0) := by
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
  intro v hv hs t
  let H := WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v
  let κ := WeilHilbertSymbol.kpFinitePlaceLocalCocycle hζ v 0 C.hc C.ρ
  let ε := kpFinitePlaceCoefficientCharacter hζ v C.ε.val C.ε.property
  let χ := kpFixedCentreRestriction hζ c C.hc C.ρ C.hJ C.s C.hs v Ω
  have hτ (i : Option F) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
      IsKPCharacterLiftWithCentre (kpFinitePlace_natCast_ne_zero v) κ H c (D v) ε χ (π i v) τ ∧
      IsEssentiallySquareIntegrable τ := by
    cases i with
    | none =>
      obtain ⟨W, _, _, τ, ht⟩ := h0 v
      obtain ⟨W', _, _, τ', hc, hi, hsq⟩ := hs
      obtain ⟨j⟩ := hc.nonempty_equiv (e v) ht.1 hi ht.2.2.2.2.1
      exact ⟨W, _, _, τ, ht.2, (isEssentiallySquareIntegrable_iff_of_equiv j).mp hsq⟩
    | some j =>
      obtain ⟨W, _, _, τ, hq, hl⟩ := (hj j v).2.2.2.2.2.2 (hv.imp_right Or.inl)
      exact ⟨W, _, _, τ, ⟨(hj j v).2.2.2.2.1, hl⟩, by
        simpa only [FixedCentreOrdinaryCondition, ite_eq_left hv] using hq⟩
  choose W gW mW τ hτ using hτ
  let Fv := (HeightOneSpectrum.adicAbv K v).Completion
  have : CharZero Fv := charZero_of_injective_algebraMap (algebraMap K _).injective
  have := LocalFieldTopology.t2Space Fv
  let := Fintype.ofFinite (rootsOfUnity n Fv)
  let : MeasurableSpace Fvˣ := borel _
  have : BorelSpace Fvˣ := ⟨rfl⟩
  let := (D v).topology
  let : MeasurableSpace (Subgroup.center (G v)) := borel _
  have hzB : BorelSpace (Subgroup.center (G v)) := ⟨rfl⟩
  have hu' (z) : ‖(χ z : ℂ)‖ = 1 := hu ⟨_, kpFinitePlaceTwistedAdelicEmbedding_mem_center
    hζ c C.hc C.ρ C.hJ C.s C.hs v z⟩
  obtain ⟨μ₀, hμ₀, νZ, hνZ, hall⟩ := @exists_kpEllipticIndicatorPair Fv _ _ _ _ _ (r' + 1) n _ _
    (primitiveRoots_finitePlaceCompletion_nonempty hζ v) (kpFinitePlace_natCast_ne_zero v)
    (kpFinitePlace_rootsOfUnity_pow v) H (Or.inr rfl) (Nat.succ_pos r') c (C.hc (.inl v))
    (kpFinitePlaceKernelCharacter hζ v C.ρ)
    (WeilHilbertSymbol.kpFinitePlaceKernelCharacter_defect hζ v C.ρ C.hcoeff)
    (D v) _ _ (borel (Subgroup.center (G v))) hzB (Measure.haar : Measure Fvˣ) _ (μ v) (haar v) ε
  apply HasKPSlicedPrescription.indicator
  intro A hfin
  obtain ⟨f, ft, _, hf, _, _, he, hh⟩ := hall χ hu' (fun i => π i v) τ (fun i => hp i v)
    (fun i => (hτ i).1.2.2.2.2.choose_spec.choose) (fun i => (hτ i).1) (fun i => (hτ i).2) t A hfin
  let c₀ := kpTraceTransferFactor Fv (r' + 1) n c
  let g₀' : SchwartzBruhat (G v) := ft
  refine ⟨c₀⁻¹ • g₀', ?_, ?_⟩
  · intro y hy
    apply hf
    intro hz
    apply hy
    simp [show g₀' y = 0 from hz]
  · intro i hi
    have heq : Character.distribution (μ v) (π i v) (hp i v) g₀' = c₀ *
        (if Nonempty ((π i v).Equiv (π t v)) then 1 else 0) :=
      (he i).trans (congrArg (c₀ * ·) (hh i hi))
    rw [map_smul, smul_eq_mul, heq]
    exact inv_mul_cancel_left₀ (kpTraceTransferFactor_ne_zero (F := Fv) (n := n) (r' + 1) c) _

end KPTraceCoverData
end Langlands.KazhdanPatterson
