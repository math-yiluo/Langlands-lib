import Langlands.Covering.KazhdanPatterson.KPFixedCentreComponents
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSelection

/-! # Weighted comparison on the orthogonal family of competitors -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Langlands.Global NumberField IsDedekindDomain
open Langlands.GeneralLinear Langlands.Automorphic
open NormalizedTwoCocycle.Extension (projection)
open KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open scoped Classical

section Tests

variable {ι : Type} {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    {π : ∀ i v, Representation ℂ (G v) (U i v)} {hπ : ∀ i v, IsAdmissible (π i v)}
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {τ : ∀ v, Representation ℂ (G v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}

/-- Weighted product comparisons on the free places. The distinguished
auxiliary test detects only indices satisfying `A`. All indices, including
those it misses, are subject to the separation requirement. -/
def HasKPAuxiliaryTypeComparison (A : ι → Prop) (μ : ∀ v, Measure (G v))
    [∀ v, (μ v).IsHaarMeasure] (π : ∀ i v, Representation ℂ (G v) (U i v))
    (hπ : ∀ i v, IsAdmissible (π i v)) (τ : ∀ v, Representation ℂ (G v) (W v))
    (hτ : ∀ v, IsAdmissible (τ v)) : Prop :=
  ∃ (B : Type) (q : B → ℂ) (w : B → ι → ℂ) (t₀ : B),
    SeparatesKPAuxiliaryTraces q w t₀ Set.univ ∧ (∀ i, w t₀ i ≠ 0 → A i) ∧
    ∀ t (f : ∀ v, SchwartzBruhat (G v)), HasSum (fun i => w t i *
      ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
      (q t * ∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v))

/-- Type indicators suffice, with the type allowed to include data from
both auxiliary places. Only the implication at the source label is needed. -/
theorem HasKPAuxiliaryTypeComparison.of_indicators {A : ι → Prop}
    {B : Type} [DecidableEq B] (t₀ : B) (label : ι → B) (ha : ∀ i, t₀ = label i → A i)
    (ht : ∀ t (f : ∀ v, SchwartzBruhat (G v)), HasSum (fun i =>
      (if t = label i then 1 else 0) * ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
      ((if t = t₀ then 1 else 0) * ∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v))) :
    HasKPAuxiliaryTypeComparison A μ π hπ τ hτ := by
  refine ⟨B, _, _, t₀, SeparatesKPAuxiliaryTraces.of_type_indicators t₀ label _, ?_, ht⟩
  intro i hi
  exact ha i (by by_contra hn; simp [hn] at hi)

end Tests

namespace KPTraceCoverData

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {hζ : (primitiveRoots n K).Nonempty} {r' : ℕ} {c : ℤ}
  (C : KPTraceCoverData hζ (r' + 1) c)

set_option maxHeartbeats 3200000

variable [CompactSpace (AdeleQuotient K)]
  (e : ∀ w : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K w ≃+* (HeightOneSpectrum.adicAbv K w).Completion)
  (S : CuspidalOperatorRealization K r') (a b : HeightOneSpectrum (𝓞 K))
  (T : Finset (HeightOneSpectrum (𝓞 K)))
set_option hygiene false in
local notation "L" => fun w => IsKPFinitePlaceGlobalLift hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property e
set_option hygiene false in
local notation "E" => fun w => IsKPFinitePlaceEllipticComponent hζ w c C.hc C.ρ C.hJ C.s C.hs
  C.ε.val C.ε.property

/-- A weighted identity on the competitor family, with the distinguished
test detecting the covered model at `a`, supplies the normalized comparison
with coverage for this free set. -/
theorem productTrace_of_auxiliaryTypeComparison
    (D : ∀ w : HeightOneSpectrum (𝓞 K),
      LocalSplitData (projection (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ)))
    (Ω : Subgroup.center C.datum.cocycle.Extension →* ℂˣ)
    {V Vt : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup Vt] [Module ℂ Vt]
    (ρ : Representation ℂ (GeneralLinear (r' + 1) (HeightOneSpectrum.adicAbv K a).Completion) V)
    (ρt : Representation ℂ (kpFinitePlaceTwistedCocycle hζ a c C.hc C.ρ).Extension Vt)
    (hρ : IsCuspidalRealizationLocalComponent S a
      (MonoidHom.comp ρ (Matrix.GeneralLinearGroup.map (e a).toRingHom)))
    (hl :
      letI := C.topology
      IsKPFinitePlaceLocalLift hζ a c C.hc C.ρ C.hJ C.s C.hs C.ε.val C.ε.property ρt ρ) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν)
      (F : Set (Submodule ℂ (Lp ℂ 2 ν))) {U : F → HeightOneSpectrum (𝓞 K) → Type}
      [∀ i w, AddCommGroup (U i w)] [∀ i w, Module ℂ (U i w)]
      (π : ∀ i w, Representation ℂ (kpFinitePlaceTwistedCocycle hζ w c C.hc C.ρ).Extension (U i w)),
      IsKPDiscreteFamily hν C.ε.val (fun X => HasKPCentralAction ν hν Ω X ∧
        E a ν hν X ∧ E b ν hν X ∧ ∀ w ∉ T, w ≠ a → w ≠ b → L w ν hν S X) F →
      ∀ hπ : ∀ (i : F) w, C.HasFixedCentreComponent w (D w) Ω (w = a ∨ w = b ∨ w ∉ T)
        (FixedCentreOrdinaryCondition w e S a b) hν i.val (π i w),
    let G := fun v : T => (kpFinitePlaceTwistedCocycle hζ v.1 c C.hc C.ρ).Extension
    letI : ∀ v, TopologicalSpace (G v) := fun v => (D v.1).topology
    haveI : ∀ v, IsTopologicalGroup (G v) := fun v => (D v.1).isTopologicalGroup
    haveI : ∀ v, T2Space (G v) := fun v => (D v.1).t2Space
    haveI : ∀ v, LocallyCompactSpace (G v) := fun v => (D v.1).locallyCompactSpace
    haveI : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
      have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
        (HeightOneSpectrum.adicAbv K v.1).Completion (r' + 1)
      exact (D v.1).totallyDisconnectedSpace
    letI : ∀ v, MeasurableSpace (G v) := fun _ => borel _
    haveI : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
    ∀ (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
      {W : T → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
      (τ : ∀ v, Representation ℂ (G v) (W v)) (ht : ∀ v, IsAdmissible (τ v)),
      HasKPAuxiliaryTypeComparison (fun i => Nonempty ((π i a).Equiv ρt)) μ
        (fun i v => π i v.1) (fun i v => (hπ i v.1).1) τ ht →
      HasKPFixedCentreProductTrace ν hν C.ε.val Ω
        (fun X => E a ν hν X ∧ ∀ v ∉ T, v ≠ b → L v ν hν S X)
        (fun Y => E a ν hν Y ∧ E b ν hν Y ∧ ∀ v ∉ T, v ≠ a → v ≠ b → L v ν hν S Y)
        (fun v : T => kpFinitePlaceTwistedAdelicEmbedding hζ v.1 c C.hc C.ρ C.hJ C.s C.hs)
        μ τ ht := by
  let := C.topology
  intro ν hν F U g m π hF hπ G
  let : ∀ v, TopologicalSpace (G v) := fun v => (D v.1).topology
  have : ∀ v, IsTopologicalGroup (G v) := fun v => (D v.1).isTopologicalGroup
  have : ∀ v, T2Space (G v) := fun v => (D v.1).t2Space
  have : ∀ v, LocallyCompactSpace (G v) := fun v => (D v.1).locallyCompactSpace
  have : ∀ v, TotallyDisconnectedSpace (G v) := fun v => by
    have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace
      (HeightOneSpectrum.adicAbv K v.1).Completion (r' + 1)
    exact (D v.1).totallyDisconnectedSpace
  let : ∀ v, MeasurableSpace (G v) := fun _ => borel _
  have : ∀ v, BorelSpace (G v) := fun _ => ⟨rfl⟩
  intro μ haar W gw mw τ ht h
  obtain ⟨B, q, w, t₀, hsep, ha, hs⟩ := h
  refine HasKPFixedCentreProductTrace.of_auxiliary_tests (fun i : F => i.val)
    (fun i (v : T) => π i v.1) (fun i v => (hπ i v.1).1) hsep ?_ ?_ hs
  · intro i
    obtain ⟨hx, hz, he, _, hout⟩ := hF.1 i.val i.property
    refine ⟨hx, hz, fun hi => ⟨he, ?_⟩, fun v => ⟨(hπ i v.1).2.2.1, (hπ i v.1).2.1⟩⟩
    intro v hv hne
    by_cases h₁ : v = a
    · subst v
      obtain ⟨j⟩ := ha i hi
      exact ⟨Vt, V, _, _, _, _, ρt, ρ, (hπ i a).2.2.1.of_equiv j, hρ, hl⟩
    exact hout v hv h₁ hne
  · intro Y hy hz hb
    apply (hF.2.2 Y hy ⟨hz, hb⟩).trans
    apply Submodule.topologicalClosure_mono
    exact sSup_le fun X hx => le_iSup_of_le ⟨⟨X, hx⟩, Set.mem_univ _⟩ le_rfl

end KPTraceCoverData
end Langlands.KazhdanPatterson
