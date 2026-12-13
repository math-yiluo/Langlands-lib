import Langlands.Covering.KazhdanPatterson.KPTraceCharacterProjection
import Langlands.Covering.KazhdanPatterson.KPFixedCentreTraceExtraction
import Langlands.Covering.KazhdanPatterson.KPFixedCentreSpan

/-! # Selecting the prescribed character in two central trace expansions -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

section Expansions

variable {Z ι κ : Type} [Group Z] {χ : ι → Z →* ℂˣ} {ψ : κ → Z →* ℂˣ}
  {a : ι → ℂ} {b : κ → ℂ} {L : Z → ℂ}

/-- The trace as a function of central translation, with a summable
expansion by unitary characters. A character can have many indices. -/
def HasKPCentralTraceExpansion (L : Z → ℂ) (χ : ι → Z →* ℂˣ) (a : ι → ℂ) : Prop :=
  (∀ i z, ‖(χ i z : ℂ)‖ = 1) ∧ ∀ z, HasSum (fun i => (χ i z : ℂ) * a i) (L z)

/-- A zero expansion has total coefficient zero at any prescribed unitary
character, by averaging normalized central translations. -/
theorem HasKPCentralTraceExpansion.zero_coefficient
    (h : HasKPCentralTraceExpansion 0 χ a) (Ω : Z →* ℂˣ) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) :
    ∑' i : {i // χ i = Ω}, a i.val = 0 := by
  let phase := fun z i => (χ i z : ℂ) / (Ω z : ℂ)
  let t := fun z i => phase z i * a i
  have ht (z) : HasSum (t z) 0 := by
    simpa [t, phase, div_mul_eq_mul_div] using (h.2 z).div_const (Ω z : ℂ)
  have he := kpTraceCharacterProjection (fun _ : Z => 0) t phase
    (fun z i => by simp [phase, h.1, hu])
    (fun z x => ⟨z * x, rfl, fun i => by
      simp only [t, phase, map_mul, Units.val_mul, mul_div_mul_comm, mul_assoc]⟩)
    (fun z => (ht z).summable) (fun z => (ht z).tsum_eq.symm) 1
  have hp : (fun i => ∀ z, phase z i = 1) = fun i => χ i = Ω := by
    funext i
    apply propext
    constructor
    · intro hi
      ext z
      exact (div_eq_one_iff_eq (Ω z).ne_zero).mp (hi z)
    · rintro hi z
      exact div_eq_one_iff_eq (Ω z).ne_zero |>.mpr (by rw [hi])
  change 0 = ∑' i : Subtype (fun i => ∀ z, phase z i = 1), t 1 i.val at he
  rw [hp] at he
  simpa [t, phase] using he.symm

/-- Two descriptions of the same centrally translated trace agree after
restricting both index sets to the prescribed character. -/
theorem HasKPCentralTraceExpansion.coefficient_eq
    (h : HasKPCentralTraceExpansion L χ a) (k : HasKPCentralTraceExpansion L ψ b)
    (Ω : Z →* ℂˣ) (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1) :
    ∑' i : {i // χ i = Ω}, a i.val = ∑' j : {j // ψ j = Ω}, b j.val := by
  classical
  let θ := Sum.elim χ ψ
  let c := Sum.elim a (fun j => -b j)
  have hz : HasKPCentralTraceExpansion 0 θ c := by
    constructor
    · rintro (i | j) z
      · exact h.1 i z
      · exact k.1 j z
    intro z
    change HasSum _ (0 : ℂ)
    rw [← add_neg_cancel (L z)]
    refine HasSum.sum (h.2 z) ?_
    simpa [θ, c, Function.comp_def] using (k.2 z).neg
  have he := hz.zero_coefficient Ω hu
  let S := {i | θ i = Ω}
  have hs : Summable c := by simpa using (hz.2 1).summable
  have hsc := hs.indicator S
  change (∑' i : S, c i.val) = 0 at he
  rw [tsum_subtype S c, Summable.tsum_sum (hsc.comp_injective Sum.inl_injective)
    (hsc.comp_injective Sum.inr_injective)] at he
  have h₁ : (fun i => S.indicator c (.inl i)) = {i | χ i = Ω}.indicator a := by
    ext i
    by_cases hi : χ i = Ω <;> simp [Set.indicator, S, θ, c, hi]
  have h₂ : (fun j => S.indicator c (.inr j)) = fun j => -{j | ψ j = Ω}.indicator b j := by
    ext j
    by_cases hj : ψ j = Ω <;> simp [Set.indicator, S, θ, c, hj]
  rw [h₁, h₂, tsum_neg, ← sub_eq_add_neg, sub_eq_zero] at he
  change (∑' i : {i | χ i = Ω}, a i.val) = ∑' j : {j | ψ j = Ω}, b j.val
  rw [tsum_subtype, tsum_subtype]
  exact he

end Expansions


open Filter MeasureTheory Langlands.Global HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}

local notation "Z" => Subgroup.center D.cocycle.Extension
local notation "H" => Lp ℂ 2 ν

/-- On a nonzero discrete subspace the prescribed central character is
unique and unitary. -/
theorem HasKPCentralAction.unitary_unique {X : Submodule ℂ H} {χ : Z →* ℂˣ}
    (hc : HasKPCentralAction ν hν χ X) (hx : IsKPDiscreteAutomorphicRepresentation ν hν ε X) :
    (∀ z, ‖(χ z : ℂ)‖ = 1) ∧ (χ = Ω ↔ HasKPCentralAction ν hν Ω X) := by
  obtain ⟨x, hmem, hn⟩ := (Submodule.ne_bot_iff X).mp hx.2.2.1
  constructor
  · intro z
    have he := congrArg norm (hc z x hmem)
    rw [norm_smul, show ‖kpL2RightAction ν hν z.val x‖ = ‖x‖ from
      (kpL2RightTranslate ν hν z.val).norm_map x] at he
    exact mul_right_cancel₀ (norm_ne_zero_iff.mpr hn) (he.symm.trans (one_mul _).symm)
  · refine ⟨fun h => h ▸ hc, fun h => ?_⟩
    ext z
    exact smul_left_injective ℂ hn ((hc z x hmem).symm.trans (h z x hmem))

/-- A comparison on central translates gives the normalized product identity
in a single sector. On the source side only the total coefficient at `Ω`
is specified. Coverage is needed before restriction to the sector. -/
theorem HasKPFixedCentreProductTrace.of_expansions
    {R B : Submodule ℂ (Lp ℂ 2 ν) → Prop}
    {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {j : ∀ v, G v →* D.cocycle.Extension} {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {τ : ∀ v, Representation ℂ (G v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}
    {ι : Type} (X : ι → Submodule ℂ H) (χ : ι → Z →* ℂˣ)
    {U : ι → P → Type} [∀ i v, AddCommGroup (U i v)] [∀ i v, Module ℂ (U i v)]
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v))
    (hu : ∀ z, ‖(Ω z : ℂ)‖ = 1)
    (hx : ∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i) ∧
      HasKPCentralAction ν hν (χ i) (X i) ∧ (χ i = Ω → R (X i)) ∧
      ∀ v, IsKPL2RightTranslationIsotypic ν hν (π i v) (j v) (X i) ∧ (π i v).IsIrreducible)
    (hs : ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → HasKPCentralAction ν hν Ω Y →
      B Y → Y ≤ (⨆ i, X i).topologicalClosure)
    (ht : ∀ f : ∀ v, SchwartzBruhat (G v), ∃ (L : Z → ℂ) (κ : Type) (ψ : κ → Z →* ℂˣ) (b : κ → ℂ),
      HasKPCentralTraceExpansion L ψ b ∧
      (∑' k : {k // ψ k = Ω}, b k.val) =
        (∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v)) ∧
      ∀ z, HasSum (fun i => (χ i z : ℂ) *
        ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)) (L z)) :
    HasKPFixedCentreProductTrace ν hν ε Ω R B j μ τ hτ := by
  have hc (i) := HasKPCentralAction.unitary_unique (Ω := Ω) (hx i).2.1 (hx i).1
  let I := {i // χ i = Ω}
  refine ⟨I, fun i => X i.val, fun i => U i.val, inferInstance, inferInstance,
    fun i => π i.val, fun i => hπ i.val, fun i => ⟨(hx i.val).1, (hc i.val).2.mp i.property,
      (hx i.val).2.2.1 i.property, (hx i.val).2.2.2⟩, ?_, ?_⟩
  · intro Y hy hz hb
    refine (hz.le_closedSpan_sector (fun i => (hx i).1) (hs Y hy hz hb)).trans
      (Submodule.topologicalClosure_mono (iSup_le fun i => ?_))
    exact le_iSup (fun k : I => X k.val) ⟨i.val, (hc i.val).2.mpr i.property⟩
  · intro f
    obtain ⟨L, κ, ψ, b, he, hb, hsum⟩ := ht f
    let a := fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v)
    have ht' : HasKPCentralTraceExpansion L χ a := ⟨fun i => (hc i).1, hsum⟩
    have ha : Summable a := by simpa using (ht'.2 1).summable
    rw [← hb, ← ht'.coefficient_eq he Ω hu]
    exact (ha.subtype {i | χ i = Ω}).hasSum

end Langlands.KazhdanPatterson
