import Langlands.Endoscopy.GenericIntertwining.SignedSteps
import Langlands.Endoscopy.GenericIntertwining.BlockTestProduct

/-! # Induction over signed inversions for classical Weyl integrals -/

noncomputable section

open MeasureTheory

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {U : Subgroup G} {χ : U →* ℂˣ}
  {V : Type v} [AddCommGroup V] [Module ℂ V]
  {D E P : Parabolic G} {a : Lift D E} {b : Lift E P} {w : Lift D P}

namespace LiftProduct.Split

variable {p : LiftProduct a b w} {X : w.Segment χ V}

/-- The three integral formulas and a measure-preserving product chart.
The second operator acts on the inducing action transported by the first lift. -/
def Calibrated (q : p.Split X) : Prop :=
  IsClosed (D.M : Set G) ∧
  ∃ (c : WeylProductCoordinates a b) (_ : MeasurableSpace a.domain)
    (_ : MeasurableSpace b.domain) (_ : MeasurableSpace w.domain)
    (μ : Measure a.domain) (ν : Measure b.domain) (ξ : Measure w.domain),
    SFinite μ ∧ SFinite ν ∧ MeasurePreserving (c.chart w) (μ.prod ν) ξ ∧
    X.Integral ξ ∧ q.left.Integral μ ∧ q.right.Integral ν

/-- The chart gives the operator identity, with the correction for the representatives. -/
theorem Calibrated.eq_comp {q : p.Split X} (h : q.Calibrated) :
    X.J = (P.map (p.align X.π)).comp (q.second.comp q.first) := by
  obtain ⟨hD, c, ma, mb, mw, μ, ν, ξ, hμ, hν, hc, hX, hl, hr⟩ := h
  exact p.eq_comp X.π c hD hX.1 hc hl.2 hr.2 hX.2

variable [SecondCountableTopology G] [MeasurableSpace G]

/-- Reductions can be composed in the order of the two factors. -/
theorem Calibrated.reduces {q : p.Split X} (h : q.Calibrated) {A B : List ℂ}
    (ha : q.left.Reduces A) (hb : q.right.Reduces B) : X.Reduces (A ++ B) := by
  obtain ⟨hD, c, ma, mb, mw, μ, ν, ξ, hμ, hν, hc, hX, hl, hr⟩ := h
  exact q.reduces hD c hc hX hl hr ha hb

end LiftProduct.Split

namespace SignedPermutation

open ClassicalTable

variable {m : ℕ} {σ : SignedPermutation m} {l : List (Root m)}

/-- A class of sections and operators indexed by the initial and final signed
orders, with arbitrary parabolics and fixed ambient Whittaker character. -/
abbrev Segments (m : ℕ) (χ : U →* ℂˣ) (V : Type v) [AddCommGroup V] [Module ℂ V] :=
  ∀ {D P : Parabolic G} (w : Lift D P),
    SignedPermutation m → SignedPermutation m → w.Segment χ V → Prop

/-- Closure under removing the last maximal step. No operator equality is assumed. -/
def Splits (S : Segments m χ V) : Prop :=
  ∀ {D P : Parabolic G} {w : Lift D P} {v σ : SignedPermutation m} {r : Root m}
    {X : w.Segment χ V}, v ≠ initial m → MaximalMove v σ r → S w (initial m) σ X →
    ∃ (E : Parabolic G) (a : Lift D E) (b : Lift E P) (p : LiftProduct a b w) (q : p.Split X),
      q.Calibrated ∧ S a (initial m) v q.left ∧ S b v σ q.right

variable {S : Segments m χ V} {X : w.Segment χ V} {C : Root m → ℂ}

/-- Induction on a nonempty path, composing along a common intermediate functional. -/
theorem ReducedPath.induction {T : ∀ {D P : Parabolic G} (w : Lift D P),
      w.Segment χ V → List ℂ → Prop}
    (path : ReducedPath σ l) (hne : σ ≠ initial m) (hs : Splits S) (hX : S w (initial m) σ X)
    (single : ∀ {D P : Parabolic G} {w : Lift D P} {v σ : SignedPermutation m}
      {r : Root m} {X : w.Segment χ V}, MaximalMove v σ r → S w v σ X → T w X [C r])
    (combine : ∀ {D E P : Parabolic G} {a : Lift D E} {b : Lift E P} {w : Lift D P}
      {p : LiftProduct a b w} {X : w.Segment χ V} {q : p.Split X} {A B : List ℂ},
      q.Calibrated → T a q.left A → T b q.right B → T w X (A ++ B)) :
    T w X (l.map C) := by
  induction path generalizing P with
  | nil => exact (hne rfl).elim
  | @snoc v σ r l path move ih =>
    by_cases hv : v = initial m
    · subst v
      have he : l.toFinset = ∅ := path.enumerates.2.trans (inversions_initial m)
      have : l = [] := by simpa using he
      subst l
      exact single move hX
    obtain ⟨E, a, b, p, q, hc, hl, hr⟩ := hs hv move hX
    rw [List.map_append, List.map_singleton]
    exact combine hc (ih hv hl) (single move hr)

/-- Ordered reduction from maximal inner reductions. -/
theorem ReducedPath.reduces [SecondCountableTopology G] [MeasurableSpace G]
    (path : ReducedPath σ l) (hne : σ ≠ initial m)
    (hs : Splits S) (hX : S w (initial m) σ X)
    (single : ∀ {D P : Parabolic G} {w : Lift D P} {v σ : SignedPermutation m}
      {r : Root m} {X : w.Segment χ V}, MaximalMove v σ r → S w v σ X → X.Reduces [C r]) :
    X.Reduces (l.map C) :=
  path.induction (T := fun _ Y A => Y.Reduces A) hne hs hX single
    fun hc ha hb => hc.reduces ha hb

/-- Coefficient comparison from maximal identities. The maximal identities
can also be obtained by testing on compactly supported outer sections. -/
theorem ReducedPath.coefficient (path : ReducedPath σ l) (hne : σ ≠ initial m)
    (hs : Splits S) (hX : S w (initial m) σ X)
    (single : ∀ {D P : Parabolic G} {w : Lift D P} {v σ : SignedPermutation m}
      {r : Root m} {X : w.Segment χ V}, MaximalMove v σ r → S w v σ X → X.Coefficient (C r)) :
    X.Coefficient (l.map C).prod := by
  apply path.induction (T := fun _ Y A => Y.Coefficient A.prod) hne hs hX
  · intro D P w v σ r X move hY
    simpa only [List.prod_singleton] using single move hY
  · intro D E P a b w p X q A B hc ha hb
    rw [List.prod_append]
    exact q.coefficient ha hb hc.eq_comp

/-- The signed inversion product is independent of the reduced order. -/
theorem coefficient_of_maximal (hne : σ ≠ initial m) (hs : Splits S) (hX : S w (initial m) σ X)
    (single : ∀ {D P : Parabolic G} {w : Lift D P} {v σ : SignedPermutation m}
      {r : Root m} {X : w.Segment χ V}, MaximalMove v σ r → S w v σ X → X.Coefficient (C r)) :
    X.Coefficient (∏ r ∈ inversions σ, C r) := by
  obtain ⟨l, path⟩ := exists_reducedPath σ
  rw [← path.enumerates.2, List.prod_toFinset _ path.enumerates.1]
  exact path.coefficient hne hs hX single

/-- A compact test at each maximal step suffices. No common region of
absolute convergence for the two outer Jacquet integrals is required. -/
theorem coefficient_of_tests [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hne : σ ≠ initial m) (hs : Splits S) (hX : S w (initial m) σ X)
    (single : ∀ {D P : Parabolic G} {w : Lift D P} {v σ : SignedPermutation m}
      {r : Root m} {X : w.Segment χ V}, MaximalMove v σ r → S w v σ X →
        ∃ (_ : MeasurableSpace w.domain) (μ : Measure w.domain), Lift.TestStep χ w μ X (C r)) :
    X.Coefficient (∏ r ∈ inversions σ, C r) := by
  apply coefficient_of_maximal hne hs hX
  intro D P w v σ r X move hY
  obtain ⟨m, μ, h⟩ := single move hY
  exact h.coefficient

end SignedPermutation
end Langlands.Endoscopy.GenericIntertwining
