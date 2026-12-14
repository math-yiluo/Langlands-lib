import Langlands.Covering.KazhdanPatterson.KPFixedCentreMovingPlace
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSingleComparison
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTargets

/-! # A common spectrum for varying regular places -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory HarmonicAnalysis Langlands.Global NumberField IsDedekindDomain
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
set_option hygiene false in
local notation "E" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

local notation "P" => HeightOneSpectrum (𝓞 K)
set_option hygiene false in
local notation "G" => fun v => (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ).Extension

variable (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)

/-- The family contains almost-everywhere lifts with both auxiliary elliptic
components and spans all such subspaces in the prescribed sector. -/
def IsNearSpectrum :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant C.datum C.rationalLift ν), Set (Submodule ℂ (Lp ℂ 2 ν)) → Prop := by
  let := C.topology
  intro ν hν F
  exact IsKPDiscreteFamily hν C.ε.val (fun X => HasKPCentralAction ν hν Ω X ∧
    E a ν hν X ∧ E b ν hν X ∧ ∀ᶠ v in cofinite, L v ν hν S X) F

/-- At `none` use a local target of the cuspidal component. At a genuine
summand retain the ordinary witnesses at auxiliary and matching places. -/
def IsNearModel (D : ∀ v : HeightOneSpectrum (𝓞 K),
    LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ))) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (_ : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) (_ : Option F) (v : P)
      {V : Type} [AddCommGroup V] [Module ℂ V], Representation ℂ (G v) V → Prop := by
  let := C.topology
  intro ν hν F i v V _ _ π
  exact match i with
    | none => ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
        (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
        C.IsFixedCentreTarget v e S (D v) Ω π τ
    | some j => C.HasFixedCentreComponent v (D v) Ω (v = a ∨ v = b ∨ L v ν hν S j.val)
        (FixedCentreOrdinaryCondition v e S a b) hν j.val π

/-- A single choice of family and local representations serves all free
sets. Local target existence is supplied independently. -/
theorem exists_nearSpectrum (D : ∀ v : HeightOneSpectrum (𝓞 K),
    LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ v c C.hc C.ρ)))
    (hmet : ∀ v, IsKPIrreducibleMeticLocalComponent n S v (e v))
    (ht : ∀ v, HasKPFixedCentreLocalTargets hζ c C.hc C.ρ C.hJ C.s C.hs v C.ε.property (e v) S Ω) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν), IsFiniteMeasure ν →
    ∃ (F : Set (Submodule ℂ (Lp ℂ 2 ν))) (U : Option F → P → Type)
      (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
      (π : ∀ i v, Representation ℂ (G v) (U i v)),
      C.IsNearSpectrum e S a b Ω hν F ∧ ∀ (i : Option F) (v : P), C.IsNearModel e S a b Ω D hν F i v (π i v) := by
  let := C.topology
  intro ν hν hfin
  have hex : ∃ F, C.IsNearSpectrum e S a b Ω hν F := by
    apply exists_kpDiscreteFamily
    intro X Y hy hu hb
    have transport (v) (hv : E v ν hν Y) : E v ν hν X := by
      obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hl, hsqt⟩ := hv
      exact ⟨Wt, W, _, _, _, _, τt, τ, hu.isotypic hy.2.1 hiso, hl, hsqt⟩
    refine ⟨hu.centralAction hb.1, transport a hb.2.1, transport b hb.2.2.1, ?_⟩
    filter_upwards [hb.2.2.2] with v hv
    obtain ⟨Wt, W, _, _, _, _, τt, τ, hiso, hcusp, hl⟩ := hv
    exact ⟨Wt, W, _, _, _, _, τt, τ, hu.isotypic hy.2.1 hiso, hcusp, hl⟩
  obtain ⟨F, hF⟩ := hex
  unfold IsNearSpectrum at hF
  have h (i : Option F) (v : P) : ∃ (U : Type) (_ : AddCommGroup U) (_ : Module ℂ U)
      (π : Representation ℂ (G v) U), C.IsNearModel e S a b Ω D hν F i v π := by
    cases i with
    | none =>
      obtain ⟨W, gw, mw, τ, hc, _, hi⟩ := hmet v
      obtain ⟨U, gu, mu, π, hp⟩ := ht v W τ hc hi (D v)
      exact ⟨U, gu, mu, π, W, gw, mw, τ, hc, hp⟩
    | some j =>
      obtain ⟨hx, hz, ha, hb, _⟩ := hF.1 j.val j.property
      apply C.exists_fixedCentreComponent v (D v) Ω (v = a ∨ v = b ∨ L v ν hν S j.val)
        (FixedCentreOrdinaryCondition v e S a b) hfin hx hz
      intro hv
      by_cases haux : v = a ∨ v = b
      · have he : E v ν hν j.val := haux.elim (fun h => h.symm ▸ ha) (fun h => h.symm ▸ hb)
        obtain ⟨U, W, g, m, g', m', π, τ, his, hl, hsq⟩ := he
        exact ⟨U, W, g, m, g', m', π, τ, his,
          by simpa only [FixedCentreOrdinaryCondition, ite_eq_left haux] using hsq, hl⟩
      · have hne := not_or.mp haux
        obtain ⟨U, W, g, m, g', m', π, τ, his, ht', hl⟩ :=
          (hv.resolve_left hne.1).resolve_left hne.2
        exact ⟨U, W, g, m, g', m', π, τ, his,
          by simpa only [FixedCentreOrdinaryCondition, ite_eq_right haux] using ht', hl⟩
  choose U g m π hπ using h
  exact ⟨F, U, g, m, π, hF, hπ⟩

/-- A moving regular comparison on the common spectrum gives the
finite-place conclusion including uniqueness for arbitrary competitors. -/
theorem globalLift_of_nearSpectrum (D : ∀ v : HeightOneSpectrum (𝓞 K),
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
      (∀ hπ : ∀ i v, IsAdmissible (π i v), HasKPMovingRegularComparison r' {a,b}
        (fun v (j : F) => L v ν hν S j.val) μ π hπ) →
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
  unfold IsNearSpectrum at hF
  have hj (i : F) (v : P) : C.HasFixedCentreComponent v (D v) Ω
      (v = a ∨ v = b ∨ L v ν hν S i.val) (FixedCentreOrdinaryCondition v e S a b)
      hν i.val (π (some i) v) := hπ (some i) v
  have h0 (v : P) : ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (τ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K v).Completion) W),
      C.IsFixedCentreTarget v e S (D v) Ω (π none v) τ := hπ none v
  have hp (i : Option F) (v : P) : IsAdmissible (π i v) ∧ (π i v).IsIrreducible := by
    cases i with
    | none =>
      obtain ⟨W, _, _, τ, ht⟩ := h0 v
      exact ⟨ht.2.2.2.2.2.choose, ht.2.2.1⟩
    | some j => exact ⟨(hj j v).1, (hj j v).2.1⟩
  have hl (i : F) (v : P) (_ : v ∉ ({a,b} : Finset P))
      (he : Nonempty ((π (some i) v).Equiv (π none v))) : L v ν hν S i.val := by
    obtain ⟨W, _, _, τ, ht⟩ := h0 v
    exact (C.globalLift_iff_target_equiv v e S (D v) Ω (π none v) τ ht (π (some i) v)
      (hF.1 i.val i.property).2.1 (hj i v).1 (hj i v).2.1 (hj i v).2.2.1).mpr he
  obtain ⟨i, hi, hsingle⟩ := (hrow (fun i v => (hp i v).1)).single (fun i v => (hp i v).2)
    hl (fun j => (hF.1 j.val j.property).2.2.2.2)
  refine ⟨i.val, (hF.1 i.val i.property).1, (hF.1 i.val i.property).2.1, hi, ?_⟩
  intro Y hy hz hout ha hb
  exact hF.eq_of_single (R := fun _ => True) (fun _ _ _ _ _ => trivial)
    i (fun j _ => hsingle j) Y hy ⟨hz, ha, hb, hout⟩ trivial

end KPTraceCoverData
end Langlands.KazhdanPatterson
