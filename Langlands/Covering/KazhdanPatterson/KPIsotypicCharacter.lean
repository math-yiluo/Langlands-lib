import Langlands.Covering.KazhdanPatterson.KPIsotypicComponentUniqueness
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFamily
import Langlands.Representation.Character.Basic

/-! # Character coefficients from the covered isotypic subspaces -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Global HarmonicAnalysis MeasureTheory.Measure Classical

attribute [local instance] trivialCoefficientAction
variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension} [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  {ν : Measure (KPAutomorphicQuotient D σ)} {hν : IsKPQuotientRightInvariant D σ ν}

section Local

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [T2Space G] [LocallyCompactSpace G]
  [TotallyDisconnectedSpace G] (μ : Measure G) [IsHaarMeasure μ]
  {j : G →* D.cocycle.Extension} {X Y : Submodule ℂ (Lp ℂ 2 ν)}

/-- The character of the irreducible admissible type generating the given subspace
along the local map. It is extended by zero if no such type exists. -/
def kpIsotypicCharacter (hν : IsKPQuotientRightInvariant D σ ν) (j : G →* D.cocycle.Extension)
    (X : Submodule ℂ (Lp ℂ 2 ν)) : Distribution G :=
  if h : ∃ χ : Distribution G, ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W)
      (π : Representation ℂ G W) (hπ : IsAdmissible π),
      IsKPL2RightTranslationIsotypic ν hν π j X ∧ π.IsIrreducible ∧
        χ = Character.distribution μ π hπ then h.choose else 0

/-- The value is independent of every choice of local model. -/
theorem kpIsotypicCharacter_eq {W : Type} [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G W} (hπ : IsAdmissible π)
    (h : IsKPL2RightTranslationIsotypic ν hν π j X) (hi : π.IsIrreducible) :
    kpIsotypicCharacter μ hν j X = Character.distribution μ π hπ := by
  unfold kpIsotypicCharacter
  split
  · rename_i hex
    obtain ⟨U, _, _, τ, hτ, ht, hj, he⟩ := hex.choose_spec
    obtain ⟨E⟩ := ht.nonempty_equiv h hτ hπ.1 hj hi
    exact he.trans (Character.distribution_eq_of_equivariant μ τ hτ π hπ E.toLinearEquiv
      (fun g v => LinearMap.congr_fun (E.isIntertwining' g) v))
  · rename_i hno
    exact (hno ⟨_, W, _, _, π, hπ, h, hi, rfl⟩).elim

/-- A unitary identification transports the character of any actual local type. -/
theorem IsKPL2UnitarilyEquivalent.isotypicCharacter_eq
    (hu : IsKPL2UnitarilyEquivalent ν hν X Y) (hc : IsClosed (Y : Set (Lp ℂ 2 ν)))
    {W : Type} [AddCommGroup W] [Module ℂ W] {π : Representation ℂ G W}
    (hπ : IsAdmissible π) (h : IsKPL2RightTranslationIsotypic ν hν π j Y)
    (hi : π.IsIrreducible) : kpIsotypicCharacter μ hν j X = kpIsotypicCharacter μ hν j Y := by
  rw [kpIsotypicCharacter_eq μ hπ (hu.isotypic hc h) hi, kpIsotypicCharacter_eq μ hπ h hi]

/-- Nonvanishing of the extended distribution gives an actual irreducible model. -/
theorem exists_isotypic_of_character_ne_zero (h : kpIsotypicCharacter μ hν j X ≠ 0) :
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module ℂ W) (π : Representation ℂ G W),
      IsAdmissible π ∧ IsKPL2RightTranslationIsotypic ν hν π j X ∧ π.IsIrreducible := by
  unfold kpIsotypicCharacter at h
  split at h
  · rename_i hex
    obtain ⟨W, _, _, π, hπ, ht, hi, _⟩ := hex.choose_spec
    exact ⟨W, _, _, π, hπ, ht, hi⟩
  · exact (h rfl).elim

end Local

section Product

variable {ι : Type} [Fintype ι] {G : ι → Type} [∀ v, Group (G v)]
  [∀ v, TopologicalSpace (G v)] [∀ v, IsTopologicalGroup (G v)]
  [∀ v, MeasurableSpace (G v)] [∀ v, BorelSpace (G v)] [∀ v, T2Space (G v)]
  [∀ v, LocallyCompactSpace (G v)] [∀ v, TotallyDisconnectedSpace (G v)]
  (μ : ∀ v, Measure (G v)) [∀ v, IsHaarMeasure (μ v)] (j : ∀ v, G v →* D.cocycle.Extension)
  (ε : A →* ℂˣ) (B : Set (Submodule ℂ (Lp ℂ 2 ν)))
  (d : Submodule ℂ (Lp ℂ 2 ν) → ℝ) (t : ℝ) (f : ∀ v, SchwartzBruhat (G v))
  (a : Submodule ℂ (Lp ℂ 2 ν) → ℂ)

/-- The discrete covered coefficient with finite tests `f`, norm label `d`, and
archimedean trace function `a`, extended by zero outside the genuine discrete
members of `B`. -/
def kpCoveredCoefficient (hν : IsKPQuotientRightInvariant D σ ν) (X : Submodule ℂ (Lp ℂ 2 ν)) : ℂ :=
  if X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε X then
    (if d X = t then ∏ v, kpIsotypicCharacter (μ v) hν (j v) X (f v) else 0) * a X
  else 0

/-- The support lies in the prescribed discrete family and norm slice. -/
theorem kpCoveredCoefficient_support {X : Submodule ℂ (Lp ℂ 2 ν)}
    (h : kpCoveredCoefficient μ j ε B d t f a hν X ≠ 0) :
    (X ∈ B ∧ IsKPDiscreteAutomorphicRepresentation ν hν ε X) ∧ d X = t := by
  unfold kpCoveredCoefficient at h
  split at h
  · rename_i hx
    refine ⟨hx, ?_⟩
    split at h
    · assumption
    · exact (h (zero_mul _)).elim
  · exact (h rfl).elim

/-- Simultaneous coefficient prescription for every collection of irreducible
admissible isotypic local models of a discrete member. -/
theorem kpCoveredCoefficient_eq {X : Submodule ℂ (Lp ℂ 2 ν)}
    (hX : X ∈ B) (hd : IsKPDiscreteAutomorphicRepresentation ν hν ε X)
    {U : ι → Type} [∀ v, AddCommGroup (U v)] [∀ v, Module ℂ (U v)]
    (π : ∀ v, Representation ℂ (G v) (U v)) (hπ : ∀ v, IsAdmissible (π v))
    (hi : ∀ v, IsKPL2RightTranslationIsotypic ν hν (π v) (j v) X ∧ (π v).IsIrreducible) :
    kpCoveredCoefficient μ j ε B d t f a hν X =
      (if d X = t then ∏ v, Character.distribution (μ v) (π v) (hπ v) (f v) else 0) * a X := by
  rw [kpCoveredCoefficient, ite_eq_left ⟨hX, hd⟩]
  simp_rw [fun v => kpIsotypicCharacter_eq (μ v) (hπ v) (hi v).1 (hi v).2]

end Product

end Langlands.KazhdanPatterson
