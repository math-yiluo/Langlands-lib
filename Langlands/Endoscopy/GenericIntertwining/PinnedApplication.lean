import Langlands.Endoscopy.GenericIntertwining.PinnedChart
import Langlands.Endoscopy.GenericIntertwining.SignedApplication

/-! # Whittaker equations from rank-one charts and a change of pinning -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter MeasureTheory InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

universe u w₁ w₂

variable {G : Type w₁} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G]
    {V : Type w₂} [AddCommGroup V] [Module ℂ V] {D P Q : Parabolic G}
    {w : Lift D P} {U : Subgroup G} {χ : U →* ℂˣ} {m : ℕ} {σ : SignedPermutation m}

variable [SecondCountableTopology G]

namespace PairAssembly

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {x : PairAssembly.{u,u} F E m} {d : Direction m}
    {l : List (Root m)} {A : ArthurLine (InversionField F E)}
    {z : ℂ} {s : ℂ}
    {π : ℂ → Representation ℂ D.M V}
    {J R : ∀ z, (D.ind (π z)).IntertwiningMap (P.ind (w.act (π z)))}

/-- A decomposition at a single parameter, with a change of pinning and
rank-one charts for each maximal move. -/
def PinnedSteps (x : PairAssembly.{u,u} F E m) (d : Direction m) (σ : SignedPermutation m)
    (z : ℂ) (X : w.Segment χ V) : Prop :=
  (σ = initial m ∧ X.Carried) ∨
    (σ ≠ initial m ∧ ∃ S : Segments m χ V, Splits S ∧ S w (initial m) σ X ∧
      ∀ {D P : Parabolic G} {a : Lift D P} {v v' : SignedPermutation m}
        {r : Root m} {Y : a.Segment χ V}, MaximalMove v v' r → S a v v' Y →
          x.PinnedChart d r z Y)

theorem PinnedSteps.coefficient {X : w.Segment χ V} (h : x.PinnedSteps d σ z X)
    (hl : l.Nodup) (he : l.toFinset = inversions σ) :
    X.Coefficient (x.factors.table.coefficients d l z).prod := by
  rw [ClassicalTable.coefficients, ← List.prod_toFinset _ hl, he]
  rcases h with ⟨rfl, h⟩ | ⟨hne, S, hs, hX, single⟩
  · rw [inversions_initial, Finset.prod_empty]
    exact h.coefficient
  apply coefficient_of_maximal hne hs hX
  intro D P a v v' r Y move hY
  exact (single move hY).coefficient

/-- The maximal steps may have different charts at different parameters. -/
def PinnedLine (x : PairAssembly.{u,u} F E m) (d : Direction m) (σ : SignedPermutation m)
    (y : w.LineEvaluations π J R) (s : ℂ) : Prop :=
  ∀ᶠ z in 𝓝[≠] s, x.PinnedSteps (w := w) d σ z ⟨π z, J z, y.Ω z, y.Ωw z⟩

/-- Continue with the Arthur scalar for the original pinning. -/
theorem PinnedLine.comparison (hA : A.Decomposes l (x.line d))
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S)
    (hr : x.PinnedLine d σ y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.Comparison y.K π J R (fun z => (y.Ω z).val) y.Ωw
      (fun z => (x.factors.table.coefficients d l z).prod) (x.factors.table.normalizer d l) s y.S := by
  refine ⟨hs, ?_, ?_, y.mero, (x.reduction d hA).rescale
    (J := fun z f => J z f) (R := fun z f => R z f) hn, y.regular⟩
  · filter_upwards [hr] with z hsteps
    exact hsteps.coefficient hl he
  · rw [← x.factors.table.coefficient_eq]
    exact (x.factors.table.product d l).coefficient_meromorphic y.S

theorem PinnedLine.whittaker (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : w.LineEvaluations π J R) (hs : s ∈ y.S)
    (hr : x.PinnedLine d σ y s)
    (hn : ∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ f : D.sections (π z), R z f = (A.scalar x.lam z)⁻¹ • J z f) :
    w.WhittakerEquation (π 0) (R 0) (y.Ω 0) (y.Ωw 0) :=
  (hr.comparison hA hl he y hs hn).whittaker y.source (x.factors.table.limit d h.stable hl he)

/-- Apply the induction to the residual lift, then translate back to the
original model, keeping the normalizing scalar of the original parameter. -/
theorem PinnedLine.exceptional (ε : Conjugator D Q) (w : Lift D D) (π : ℂ → Representation ℂ D.M V)
    {J R : ∀ z, (Q.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z))))}
    (hA : A.Decomposes l (x.line d)) (h : x.Transport σ)
    (hl : l.Nodup) (he : l.toFinset = inversions σ)
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R)
    (hε : ε.rep ∈ y.K) (hs : s ∈ y.S)
    (hr : x.PinnedLine d σ y s)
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
  have hc := ε.comparison w π (Ωε := y.Ω) hε (hr.comparison hA hl he y hs hn')
  exact hc.exceptional hε y.source (x.factors.table.limit d h.stable hl he)

end PairAssembly
end Langlands.Endoscopy.GenericIntertwining
