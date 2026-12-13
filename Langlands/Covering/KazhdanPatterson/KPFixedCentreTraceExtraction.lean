import Langlands.Covering.KazhdanPatterson.KPRankTwoLiftFromTraces
import Langlands.Covering.KazhdanPatterson.KPFixedCentreGlobalLiftStatement
import Langlands.Representation.Character.ProductTraceMultiplicityOne

/-! # Extracting a subspace from a product trace identity in one central character

The multiplicities are encoded by the index type of the sum. A closed span condition
controls the actual subspaces of the automorphic quotient, including any other
irreducible subspace satisfying the specified conditions.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global HarmonicAnalysis

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}
  {Ω : Subgroup.center D.cocycle.Extension →* ℂˣ} {ε : A →* ℂˣ}

/-- A normalized product trace identity on a finite set of places. `R` gives
the conditions on each summand, for example lifting away from a finite set and
prescribed local types at auxiliary places. The family must span the competitors
satisfying `B` in the same central character. -/
def HasKPFixedCentreProductTrace (ν : Measure (KPAutomorphicQuotient D σ))
    (hν : IsKPQuotientRightInvariant D σ ν) (ε : A →* ℂˣ)
    (Ω : Subgroup.center D.cocycle.Extension →* ℂˣ)
    (R B : Submodule ℂ (Lp ℂ 2 ν) → Prop)
    {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    (j : ∀ v, G v →* D.cocycle.Extension) (μ : ∀ v, Measure (G v)) [∀ v, (μ v).IsHaarMeasure]
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    (τ : ∀ v, Representation ℂ (G v) (W v)) (hτ : ∀ v, IsAdmissible (τ v)) : Prop :=
  ∃ (ι : Type) (X : ι → Submodule ℂ (Lp ℂ 2 ν)) (U : ι → P → Type)
    (_ : ∀ i v, AddCommGroup (U i v)) (_ : ∀ i v, Module ℂ (U i v))
    (π : ∀ i v, Representation ℂ (G v) (U i v)) (hπ : ∀ i v, IsAdmissible (π i v)),
    (∀ i, IsKPDiscreteAutomorphicRepresentation ν hν ε (X i) ∧
      HasKPCentralAction ν hν Ω (X i) ∧ R (X i) ∧
      ∀ v, IsKPL2RightTranslationIsotypic ν hν (π i v) (j v) (X i) ∧ (π i v).IsIrreducible) ∧
    (∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → HasKPCentralAction ν hν Ω Y →
      B Y → Y ≤ (⨆ i, X i).topologicalClosure) ∧
    ∀ f : ∀ v, SchwartzBruhat (G v),
      HasSum (fun i => ∏ v, Character.distribution (μ v) (π i v) (hπ i v) (f v))
        (∏ v, Character.distribution (μ v) (τ v) (hτ v) (f v))

/-- In a normalized identity with irreducible target there is just one summand,
and each competitor in the closed span equals it as a subspace. -/
theorem HasKPFixedCentreProductTrace.extract
    {R B : Submodule ℂ (Lp ℂ 2 ν) → Prop}
    {P : Type} [Fintype P] {G : P → Type} [∀ v, Group (G v)]
    [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
    [∀ v, T2Space (G v)] [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
    [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)]
    {j : ∀ v, G v →* D.cocycle.Extension} {μ : ∀ v, Measure (G v)} [∀ v, (μ v).IsHaarMeasure]
    {W : P → Type} [∀ v, AddCommGroup (W v)] [∀ v, Module ℂ (W v)]
    {τ : ∀ v, Representation ℂ (G v) (W v)} {hτ : ∀ v, IsAdmissible (τ v)}
    (h : HasKPFixedCentreProductTrace ν hν ε Ω R B j μ τ hτ) (hi : ∀ v, (τ v).IsIrreducible) :
    ∃ V, IsKPDiscreteAutomorphicRepresentation ν hν ε V ∧ HasKPCentralAction ν hν Ω V ∧
      R V ∧ (∀ v, IsKPL2RightTranslationIsotypic ν hν (τ v) (j v) V) ∧
      ∀ Y, IsKPDiscreteAutomorphicRepresentation ν hν ε Y → HasKPCentralAction ν hν Ω Y →
        B Y → Y = V := by
  obtain ⟨ι, X, U, _, _, π, hπ, hX, hspan, hsum⟩ := h
  obtain ⟨i, hsingle, he⟩ := Character.productTraceMultiplicityOne P G μ W τ hτ ι U π hπ hi
    (fun k v => ((hX k).2.2.2 v).2) hsum
  obtain ⟨hd, hc, hr, hp⟩ := hX i
  refine ⟨X i, hd, hc, hr, fun v => (hp v).1.of_equiv (he v).some, ?_⟩
  intro Y hy hz hb
  have hle : Y ≤ X i := (hspan Y hy hz hb).trans
    (Submodule.topologicalClosure_minimal _ (iSup_le fun k => le_of_eq (congrArg X (hsingle k)))
      hd.2.1)
  exact (hd.2.2.2.2 Y hle hy.2.1 hy.2.2.2.1).resolve_left hy.2.2.1

end Langlands.KazhdanPatterson
