import Langlands.Endoscopy.GenericIntertwining.ClassicalPinned

/-! # Pinned diagram action on classical root matrices -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned
open scoped Classical

universe u v

namespace PinnedRoot

variable {n : ℕ}

/-- Differential of inverse transpose conjugated by the alternating
antidiagonal matrix. -/
def unitary (X : Matrix (Fin n) (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun i j => (- (-1 : ℂ) ^ (i.val + j.val)) * X j.rev i.rev

/-- The two copies of the axes are indexed by `false` and `true`.
Exchange the two copies of the last axis. -/
def swap (a : Bool × Fin n) : Bool × Fin n :=
  if a.2.val + 1 = n then (!a.1, a.2) else a

abbrev Square (n : ℕ) := Matrix (Bool × Fin n) (Bool × Fin n) ℂ

def orthogonal (X : Square n) : Square n := Matrix.of fun i j => X (swap i) (swap j)

/-- The plus case corresponds to `eᵢ + eⱼ`, the minus case to `eᵢ - eⱼ`. -/
def vector (i j : Fin n) (plus : Bool) : Square n :=
  Matrix.single (false, i) (plus, j) 1 - Matrix.single (!plus, j) (true, i) 1

def root (i j : Fin n) (plus : Bool) : Lattice n :=
  axis i + if plus then axis j else -axis j

variable {G : Type u} [Group G] [TopologicalSpace G] {k : Kind}
  (L : Levi k n) (η : G →ₜ* ℂˣ) (β : Weight n) (V : FiniteRepresentation.{0,u,v} ℂ G)

/-- Realization of one weight space in the linear dual group with
negative reversal on the coordinates. -/
def UnitaryModel : Prop :=
  k = .linear ∧ (∀ x (i : Fin n), L.galois.act x i = -x i.rev) ∧
  ∃ (B : Module.Basis ↥(lines L β) ℂ V) (read : V →ₗ[ℂ] Matrix (Fin n) (Fin n) ℂ),
    Function.Injective read ∧
    (∀ a : ↥(lines L β), ∀ i j : Fin n, i < j → a.val = axis i - axis j →
      read (B a) = Matrix.single i j 1) ∧
    ∀ g x, read (V.representation g x) = if η g = 1 then read x else unitary (read x)

/-- Realization in the even special orthogonal dual group with a
transposition of the last two isotropic coordinates. -/
def OrthogonalModel : Prop :=
  k = .even ∧ (∀ x (i : Fin n), L.galois.act x i =
    if i.val + 1 = n then -x i else x i) ∧
  ∃ (B : Module.Basis ↥(lines L β) ℂ V) (read : V →ₗ[ℂ] Square n),
    Function.Injective read ∧
    (∀ a : ↥(lines L β), ∀ i j : Fin n, i < j → ∀ plus : Bool, a.val = root i j plus →
      read (B a) = vector i j plus) ∧
    ∀ g x, read (V.representation g x) = if η g = 1 then read x else orthogonal (read x)

/-- Trivial diagram action with the specified dimension. -/
def SplitModel : Prop :=
  (∀ x, L.galois.act x = x) ∧ (∀ (g : G) x, V.representation g x = x) ∧
  Nonempty (Module.Basis ↥(lines L β) ℂ V)

end PinnedRoot

open PinnedRoot

/-- All three matrix models give a signed basis of the kind required
for the comparison of pinned classes. -/
def PinnedRootMatricesStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] (η : G →ₜ* ℂˣ), η ^ 2 = 1 →
  ∀ {k : Kind} {n : ℕ} (L : Levi k n), L.Standard →
  ∀ (β : Weight n) (V : FiniteRepresentation.{0,u,v} ℂ G),
    SplitModel L β V ∨ UnitaryModel L η β V ∨ OrthogonalModel L η β V → RootBasis L η β V

end Langlands.Endoscopy.GenericIntertwining
