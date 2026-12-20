import Langlands.Endoscopy.GenericIntertwining.PairApplication
import Langlands.Endoscopy.GenericIntertwining.SignedReduction
import Langlands.Endoscopy.GenericIntertwining.EmptyStep

/-! # Classical Whittaker equations from maximal steps -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter MeasureTheory InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u v w₁ w₂

variable {G : Type w₁} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type w₂} [AddCommGroup V] [Module ℂ V] {D P Q : Parabolic G}
    {w : Lift D P} {U : Subgroup G} {χ : U →* ℂˣ} {m : ℕ} {σ : SignedPermutation m}

/-- Data for a step carrying the full parabolic, with the two Jacquet
integrals on cells related by right multiplication of the long representative. -/
def Lift.Segment.Carried (X : w.Segment χ V) : Prop :=
  (∃ e : Conjugator D P, e.toLift = w) ∧ IsClosed (D.M : Set G) ∧
    (∃ (_ : MeasurableSpace w.domain) (μ : Measure w.domain), IsProbabilityMeasure μ ∧
      X.Integral μ) ∧
    ∃ (c : JacquetCell U) (ω : Module.Dual ℂ V),
      (∀ f, (c.pullback w.rep).HasIntegral χ D X.π ω f (X.source.val f)) ∧
      (∀ f, c.HasIntegral χ P (w.act X.π) ω f (X.target.val f))

theorem Lift.Segment.Carried.coefficient {X : w.Segment χ V} (h : X.Carried) :
    X.Coefficient 1 := by
  obtain ⟨⟨e, rfl⟩, hD, ⟨m, μ, hm, hπ, hJ⟩, c, ω, hs, ht⟩ := h
  exact e.coefficient_one X.π hD hπ hJ c χ ω hs ht

variable [SecondCountableTopology G]

/-- The induction inputs for a signed arrangement. Each maximal move uses either
induction in stages with the two outer Jacquet formulas or a compact test.
The initial arrangement uses the single conjugator and no maximal moves. -/
def SignedPermutation.MaximalSteps (σ : SignedPermutation m) (X : w.Segment χ V)
    (C : Root m → ℂ) : Prop :=
  (σ = initial m ∧ X.Carried) ∨
    (σ ≠ initial m ∧ ∃ S : Segments m χ V, Splits S ∧ S w (initial m) σ X ∧
      ∀ {D P : Parabolic G} {a : Lift D P} {v v' : SignedPermutation m}
        {r : Root m} {Y : a.Segment χ V}, MaximalMove v v' r → S a v v' Y →
          Y.Reduces [C r] ∨ (BorelSpace G ∧ ∃ (_ : MeasurableSpace a.domain)
            (μ : Measure a.domain), Lift.TestStep χ a μ Y (C r)))

/-- The order of enumeration for the scalar product may differ from the order
in which the operators are split. -/
theorem SignedPermutation.MaximalSteps.coefficient {X : w.Segment χ V} {C : Root m → ℂ}
    {l : List (Root m)} (h : MaximalSteps σ X C) (hl : l.Nodup)
    (he : l.toFinset = inversions σ) : X.Coefficient (l.map C).prod := by
  rw [← List.prod_toFinset _ hl, he]
  rcases h with ⟨rfl, h⟩ | ⟨hne, S, hs, hX, single⟩
  · rw [inversions_initial, Finset.prod_empty]
    exact h.coefficient
  apply coefficient_of_maximal hne hs hX
  intro D P a v v' r Y move hY
  rcases single move hY with hred | ⟨hb, ma, μ, ht⟩
  · intro f
    simpa only [List.prod_singleton] using hred.coefficient f
  · exact ht.coefficient

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {x : PairAssembly.{u,v} F E m} {d : Direction m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {g : Root m → List ShahidiGrade} {s : ℂ}
    {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z)))}

/-- Use the grades of the maximal problems on a punctured convergence region. -/
def Steps (x : PairAssembly.{u,v} F E m) (d : Direction m) (σ : SignedPermutation m)
    (g : Root m → List ShahidiGrade) (y : w.LineEvaluations π J R) (s : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] s, MaximalSteps (w := w) σ ⟨π z, J z, y.Ω z, y.Ωw z⟩
    (fun r => (x.line d r).shahidi x.lam (g r) (slope d r) z)

/-- Assemble the comparison with the Arthur scalar on the punctured line.
The grade matching is required only near the starting point. -/
theorem Steps.comparison (hA : A.Decomposes l (x.line d))
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : x.Steps d σ g y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.Comparison y.K π J R (fun z => (y.Ω z).val) y.Ωw
      (fun z => (x.factors.table.coefficients d l z).prod) (x.factors.table.normalizer d l) s y.S := by
  refine ⟨hs, ?_, ?_, y.mero, (x.reduction d hA).rescale
    (J := fun z f => J z f) (R := fun z f => R z f) hn, y.regular⟩
  · filter_upwards [hg.coefficients, hr] with z hz hsteps
    rw [← hz]
    exact hsteps.coefficient hl he
  · rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S

theorem Steps.whittaker (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : x.Steps d σ g y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) :=
  (hr.comparison hA hl he y hs hg hn).whittaker y.source (x.factors.table.limit d h.stable hl he)

/-- Apply the induction to the residual lift, then translate back to the
original model, keeping the normalizing scalar of the original parameter. -/
theorem Steps.exceptional (ε : Conjugator D Q) (w : Lift D D) (π : ℂ → Representation ℂ D.M V)
    {J R : ∀ z, (Q.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ y.K) (hs : s ∈ y.S) (hg : x.MatchesGrades d l g s)
    (hr : x.Steps d σ g y s)
    {B : ArthurLine (InversionField F E)} (hb : B.roots.Perm A.roots)
    (h₀ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0)
    (h₁ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1)
    (h₂ : ∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : Q.sections (ε.toLift.act (π z)),
      R z f = (B.scalar x.lam z)⁻¹ • J z f) :
    w.ExceptionalEquation ε (π 0) (ε.translate w (π 0) (R 0)) (y.Ω 0)
      (ε.target w (π 0) (y.Ωw 0)) := by
  have hn' : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : Q.sections (ε.toLift.act (π z)),
      R z f = (A.scalar x.lam z)⁻¹ • J z f := by
    filter_upwards [ArthurLine.scalar_congr x.lam hb h₀ h₁ h₂, hn] with z eq hz
    rwa [← eq]
  have hc := ε.comparison w π (Ωε := y.Ω) hε (hr.comparison hA hl he y hs hg hn')
  exact hc.exceptional hε y.source (x.factors.table.limit d h.stable hl he)

end PairAssembly
end Langlands.Endoscopy.GenericIntertwining
