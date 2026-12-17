import Langlands.Endoscopy.SimultaneousTransfer

/-! # Transfer on successive layers of the Levi filtration -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

universe u v w

/-- The proper Levi layers. Degree zero here is the first layer above the
ambient cuspidal subspace. Each non-top pair uses a representative Levi. -/
structure Layers (D : Diagram.{u,v,w}) where
  degree : D.Proper → ℕ
  bounded : ∃ N, ∀ p, degree p < N
  reps : Set D.Proper
  label : D.Plus → Option D.Proper
  top_iff : ∀ i, label i = none ↔ ∃ e, D.top e = i
  proper : ∀ e r, label (D.pair e r) ≠ none
  representative : ∀ p i, label i = some p → p ∈ reps
  /-- Weyl-invariant cuspidal classes. -/
  cusp : ∀ p, Submodule ℂ (D.levi p).Q
  /-- Stable cuspidal classes on a proper pair, before imposing automorphisms. -/
  stableCusp : ∀ i, Submodule ℂ (D.stable i).Q
  /-- Individual transfers on proper Levis. -/
  transfer : ∀ p i, label i = some p → (D.levi p).Q →ₗ[ℂ] (D.stable i).Q

namespace Layers

variable {D : Diagram.{u,v,w}} (L : Layers D)

def sourceBelow (n : ℕ) (x : D.source.Q) : Prop :=
  ∀ p, n ≤ L.degree p → D.constant p x = 0

def targetBelow (n : ℕ) (y : D.Extended) : Prop :=
  ∀ p i, L.label i = some p → n ≤ L.degree p → y i = 0

abbrev AtDegree (n : ℕ) := {p // p ∈ L.reps ∧ L.degree p = n}

abbrev Fiber (p : D.Proper) := {i // L.label i = some p}

/-- Constant terms identify the source graded pieces, in representative coordinates. -/
structure SourceGrading : Prop where
  leading : ∀ n x, L.sourceBelow (n+1) x → ∀ p : L.AtDegree n,
    D.constant p.val x ∈ L.cusp p.val
  detect : ∀ n x, L.sourceBelow (n+1) x →
    (∀ p : L.AtDegree n, D.constant p.val x = 0) → L.sourceBelow n x
  lift : ∀ n (a : ∀ p : L.AtDegree n, L.cusp p.val),
    ∃ x, L.sourceBelow (n+1) x ∧ ∀ p : L.AtDegree n, D.constant p.val x = (a p).val

/-- Only the inclusion on the target graded pieces is needed. -/
def TargetLeading : Prop :=
  ∀ n y, y ∈ D.simultaneous → L.targetBelow (n+1) y →
    ∀ p : L.AtDegree n, ∀ i : L.Fiber p.val, y i.val ∈ L.stableCusp i.val

/-- Detection on the invariant cuspidal subspace for each proper Levi. -/
def ProperDetection : Prop :=
  ∀ p ∈ L.reps, ∀ a ∈ L.cusp p,
    (∀ i : L.Fiber p, L.transfer p i.val i.property a = 0) → a = 0

/-- Lifting for the individual proper Levi cuspidal pieces with pair invariance. -/
def ProperLifting : Prop :=
  ∀ p ∈ L.reps, ∀ y : ∀ i : L.Fiber p, (D.stable i.val).Q,
    (∀ i, y i ∈ L.stableCusp i.val ⊓ D.fixed i.val) →
    ∃ a : L.cusp p, ∀ i, L.transfer p i.val i.property a.val = y i

/-- The extended map is given by the transfers of constant terms. Its top
components satisfy the relevant and irrelevant constant-term equations. -/
structure Comparison (T : D.source.Q →ₗ[ℂ] D.Elliptic)
    (U : D.source.Q →ₗ[ℂ] D.Extended) : Prop where
  top : ∀ x, D.forgetLevis (U x) = T x
  levi : ∀ x p i (h : L.label i = some p), U x i = L.transfer p i h (D.constant p x)
  invariant : ∀ x i, U x i ∈ D.fixed i
  relevant : ∀ x e r, D.restrict e r (T x e) = U x (D.pair e r)
  irrelevant : ∀ x e r, D.auxRestrict e r (T x e) = 0

end Layers

/-- Kernel detection by descending the largest possible degree of a nonzero constant term. -/
def FilteredInjectivityStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (L : Layers D), D.Covered → L.SourceGrading →
    L.ProperDetection → ∀ T U, L.Comparison T U →
    (∀ x ∈ D.cuspidal, T x = 0 → x = 0) → Function.Injective T

/-- The inverse inclusion on cuspidal classes, together with comparison, gives equality. -/
def FilteredCuspidalStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (L : Layers D) (T U), L.Comparison T U →
    D.cuspidalTarget ≤ D.cuspidal.map T → D.cuspidal.map T = D.cuspidalTarget

/-- Subtract lifts of successive highest-degree proper components, then use
the cuspidal inclusion at the bottom. -/
def FilteredImageStatement : Prop :=
  ∀ (D : Diagram.{u,v,w}) (L : Layers D), L.SourceGrading → L.TargetLeading →
    L.ProperLifting → ∀ T U, L.Comparison T U →
    D.cuspidalTarget ≤ D.cuspidal.map T → LinearMap.range T = D.projected

end Langlands.Endoscopy.SimultaneousTransfer
