import Langlands.Stabilization.Global.FamilyLifting
import Langlands.Stabilization.Global.SupplementaryTraces

/-! # Local vanishing of nonnegative character coefficients -/

noncomputable section
set_option autoImplicit false
open scoped Classical ComplexOrder
open Langlands.Analysis.OperatorIdeals Langlands.Archimedean

namespace Langlands.Stabilization.Global

universe i r k z y

/-- Local endoscopic coordinates, including nonelliptic data. The source
test space uses the chosen chart for the twisted space. -/
structure LocalFamily where
  source : Type
  tests : Submodule ℂ (source → ℂ)
  E : Type i
  [finite : Fintype E]
  H : E → Type
  [group : ∀ e, Group (H e)]
  [topology : ∀ e, TopologicalSpace (H e)]
  [topGroup : ∀ e, IsTopologicalGroup (H e)]
  K : ∀ e, Subgroup (H e)
  compact : ∀ e, IsCompact (K e : Set (H e))
  Q : ∀ e, Submodule ℂ (H e → ℂ)
  volume : ∀ e, HaarData (H e)
  regular : E → Type r
  row : ∀ e, OrbitalPair tests (Q e) (regular e)

attribute [instance] LocalFamily.finite LocalFamily.group LocalFamily.topology LocalFamily.topGroup

namespace LocalFamily
variable (A : LocalFamily.{i,r})

abbrev Fam := {g : ∀ e, ↥(A.Q e) // ∃ f : A.tests,
  ∀ e, (A.row e).transfer f = (A.row e).stable (g e)}

structure Bound where
  coeff : ∀ e, Submodule ℂ (A.K e → ℂ)
  finite : ∀ e, FiniteDimensional ℂ (coeff e)

variable {A}

def Bound.Contains (b : A.Bound) (X : A.Fam) : Prop :=
  ∀ e, ∀ x : A.H e,
    (fun u : A.K e => (X.val e).val (u.val⁻¹ * x)) ∈ b.coeff e ∧
    (fun u : A.K e => (X.val e).val (x * u.val)) ∈ b.coeff e

structure Expansion (A : LocalFamily.{i,r}) where
  I : Type k
  coord : I → A.E
  rep : ∀ l : I, TestAction.{z} (A.volume (coord l)) (A.Q (coord l))
  irreducible : ∀ l, IsTopologicallyIrreducible (rep l).π
  c : I → ℝ
  nonneg : ∀ l, 0 ≤ c l

namespace Expansion
variable (P : A.Expansion)

def character (l : P.I) (X : A.Fam) : ℂ :=
  operatorTrace ((P.rep l).act (X.val (P.coord l)))

def term (l : P.I) (X : A.Fam) : ℂ := P.c l * P.character l X

def Bounded : Prop :=
  ∀ b : A.Bound, ∃ U : Finset P.I, ∀ X, b.Contains X → ∀ l ∉ U, P.term l X = 0

/-- `j` records one occurrence of an elliptic lift in an ambient group.
The same orbit can occur in different groups or through different embeddings. -/
structure Rows where
  O : A.E → Type
  basis : ∀ m, O m → LiftedTrace.{y} (A.volume m) (A.Q m)
  J : Type i
  ambient : J → A.E
  orbit : J → Σ m, O m
  ordinary : ∀ m, Submodule ℂ (A.H m → ℂ)
  descend : ∀ j, A.Q (ambient j) →ₗ[ℂ] ordinary (orbit j).1
  lift : ∀ j, LiftedTrace.{y} (A.volume (orbit j).1) (ordinary (orbit j).1)
  γ : J → ℝ
  positive : ∀ j, 0 < γ j
  terms : P.I → Finset J
  belongs : ∀ l, ∀ j ∈ terms l, ambient j = P.coord l
  n : P.I → J → ℂ
  head : P.I → J
  diagonal : ∀ l, head l ∈ terms l ∧ n l (head l) ≠ 0
  norm : (Σ m, O m) → ℝ
  dim : (Σ m, O m) → ℕ

namespace Rows
variable {P} (R : P.Rows)

abbrev Orbit := Σ m, R.O m

def trace (j : R.J) (X : A.Fam) : ℂ :=
  (R.lift j).value (R.descend j (X.val (R.ambient j)))

def Expands : Prop := ∀ l X, P.character l X =
  ∑ j ∈ R.terms l, R.n l j * R.γ j * R.trace j X

def leading (l : P.I) := R.orbit (R.head l)

/-- Only closure towards leading orbits is necessary. -/
def FiniteBlocks : Prop :=
  ∀ o : R.Orbit, ∃ B : Finset R.Orbit, o ∈ B ∧
    ∀ l, ∀ j ∈ R.terms l, R.n l j ≠ 0 → R.orbit j ∈ B → R.leading l ∈ B

def Triangular : Prop :=
  ∀ l, ∀ j ∈ R.terms l, R.n l j ≠ 0 →
    R.norm (R.orbit j) ≤ R.norm (R.leading l) ∧
    (R.norm (R.orbit j) = R.norm (R.leading l) →
      R.dim (R.leading l) ≤ R.dim (R.orbit j) ∧
      (R.dim (R.leading l) = R.dim (R.orbit j) → 0 < R.n l j))

def Interpolates : Prop := ∀ m, ∀ U : Finset (R.O m), ∀ c : ↥U → ℂ,
  ∃ f : A.Q m, ∀ a : ↥U, (R.basis m a.val).value f = c a

/-- A bounded section of the common cuspidal data on a Levi. Only a
finite list of trace values has to be respected at any one time. -/
def Sections : Prop :=
  ∀ o : R.Orbit, ∃ (b : A.Bound) (V : Set R.Orbit), o ∈ V ∧ (∀ t ∈ V, t.1 = o.1) ∧
    ∀ U : Finset R.J, ∀ f : ∀ m, ↥(A.Q m), ∃ X : A.Fam, b.Contains X ∧
      ∀ j ∈ U, R.trace j X = if R.orbit j ∈ V then
        (R.basis (R.orbit j).1 (R.orbit j).2).value (f (R.orbit j).1) else 0

def entry (o : R.Orbit) (l : P.I) : ℂ :=
  ∑ j ∈ R.terms l, if R.orbit j = o then R.n l j * R.γ j else 0

def contribution (o : R.Orbit) (l : P.I) : ℂ := P.c l * R.entry o l

end Rows
end Expansion
end LocalFamily

/-- Isolation at bounded type, the equations (3.5.8), and local vanishing
as in Arthur, Lemma 3.5.2. -/
def HeckeLocalStatement : Prop :=
  ∀ {A : LocalFamily.{i,r}} (P : LocalFamily.Expansion.{i,r,k,z} A)
    (R : LocalFamily.Expansion.Rows.{i,r,y,k,z} P),
    R.Interpolates → R.Sections → R.Expands →
    (∀ o : R.Orbit, ∃ b : A.Bound, ∀ U : Finset P.I, ∃ X : A.Fam, b.Contains X ∧
      ∀ l ∈ U, P.character l X = R.entry o l) ∧
    (P.Bounded → ∀ o : R.Orbit, (Function.support (R.contribution o)).Finite ∧
      ∃ X : A.Fam, ∀ l, P.term l X = R.contribution o l) ∧
    (P.Bounded → (∀ X, ∑' l, P.term l X = 0) →
      (∀ o : R.Orbit, ∑' l, R.contribution o l = 0) ∧
      (R.FiniteBlocks → R.Triangular → ∀ l, P.c l = 0))

end Langlands.Stabilization.Global
