import Langlands.Endoscopy.GenericIntertwining.OppositeRootMatrices
import Langlands.WeilDeligne.LinearAlgebraStatements
import Langlands.Weil.Representation.SubquotientContinuity
import Langlands.WeilDeligne.Invariants

/-! # Weil–Deligne pairs on matrix weight spaces -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open OppositeRoot WeilDeligneRepresentation.LinearAlgebra
open scoped Matrix

universe t u v

namespace MatrixWeight

variable {T : Type t} [AddCommGroup T] {n : ℕ} {G : Type u} [Group G] {ν : G →* ℂˣ}
    {A : WeilDeligneRepresentation.{0,u,v} ℂ G ν}

/-- The support restriction defining a weight space in a matrix algebra. -/
def Supported (ξ : Fin n → T) (β : T) (X : Mat n) : Prop :=
  ∀ i j, X i j ≠ 0 → ξ i - ξ j = β

/-- Weight space inside the given ambient representation. -/
def space (R : A →ₗ[ℂ] Mat n) (ξ : Fin n → T) (β : T) : Submodule ℂ A where
  carrier := {x | Supported ξ β (R x)}
  zero_mem' := by simp [Supported]
  add_mem' := by
    intro x y hx hy i j h
    by_cases ex : R x i j = 0
    · exact hy i j (fun ey => h (by simp [ex,ey]))
    · exact hx i j ex
  smul_mem' := by
    intro c x hx i j h
    exact hx i j (fun ex => h (by simp [ex]))

/-- The ordinary group action on a stable subspace. -/
def stableRep (S : Submodule ℂ A) (h : IsStable A S) : Subrepresentation A.representation where
  toSubmodule := S
  apply_mem_toSubmodule g := h.1 g

/-- Restriction to a subspace stable for the group and the monodromy operator. -/
def subpair (S : Submodule ℂ A) (h : IsStable A S) : WeilDeligneRepresentation.{0,u,v} ℂ G ν where
  toFiniteRepresentation := FiniteRepresentation.of (stableRep S h).toRepresentation
  monodromy := A.monodromy.restrict (fun _ hx => h.2 hx)
  nilpotent := by
    exact Module.End.isNilpotent.restrict
      (fun (x : A) (hx : x ∈ S) => show A.monodromy x ∈ S from h.2 hx) A.nilpotent
  covariance g := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact LinearMap.congr_fun (A.covariance g) x.val

/-- Coordinate blocks of the conjugating matrix. For an outer action
they match opposite labels, compensating the transpose. -/
def Blocks (ξ : Fin n → T) (outer : Bool) (U : Mat n) : Prop :=
  ∀ i j, U i j ≠ 0 → ξ i = if outer then -ξ j else ξ j

/-- Conditions on one ambient matrix realization before taking weights. -/
structure Adjoint (A : WeilDeligneRepresentation.{0,u,v} ℂ G ν)
    (R : A →ₗ[ℂ] Mat n) (ξ : Fin n → T) : Prop where
  injective : Function.Injective R
  star : ∀ x, (R x)ᴴ ∈ LinearMap.range R
  group : ∀ g : G, ∃ (U : (Mat n)ˣ) (outer : Bool), Blocks ξ outer U.val ∧
    ∀ x, R (A.representation g x) = act U outer (R x)
  mono : ∃ N : Mat n, Blocks ξ false N ∧ ∀ x, R (A.monodromy x) = N * R x - R x * N

end MatrixWeight

open MatrixWeight

/-- Weight restriction of an adjoint pair gives continuous pairs with
opposite weights related by genuine duality. -/
def MatrixWeightPairsStatement : Prop :=
  ∀ {T : Type t} [AddCommGroup T] {n : ℕ} {G : Type u} [Group G] [TopologicalSpace G]
    {ν : G →* ℂˣ} (A : WeilDeligneRepresentation.{0,u,v} ℂ G ν),
    A.toFiniteRepresentation.IsContinuous →
  ∀ (R : A →ₗ[ℂ] Mat n) (ξ : Fin n → T), MatrixWeight.Adjoint A R ξ →
    ∃ h : ∀ β, IsStable A (space R ξ β),
      let D := fun β => subpair (space R ξ β) (h β)
      (∀ β, (D β).toFiniteRepresentation.IsContinuous) ∧
      ∀ β, Nonempty (WeilDeligneRepresentation.Equiv (D β).dual (D (-β)))

end Langlands.Endoscopy.GenericIntertwining
