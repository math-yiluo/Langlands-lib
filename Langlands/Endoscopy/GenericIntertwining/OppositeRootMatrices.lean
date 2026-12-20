import Langlands.WeilDeligne.Dual
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.Analysis.Complex.Basic

/-! # Opposite matrix weight spaces as dual Weil–Deligne pairs -/

namespace Langlands.Endoscopy.GenericIntertwining

open scoped Matrix

universe u v w

namespace OppositeRoot

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- Both ordinary conjugation and the differential of twisted inverse
transpose occur in classical adjoint actions. -/
def act {n : ℕ} (U : (Mat n)ˣ) (outer : Bool) (X : Mat n) : Mat n :=
  U.val * (if outer then -Xᵀ else X) * (U⁻¹).val

end OppositeRoot

open OppositeRoot

/-- The trace pairing identifies opposite weight spaces, including
monodromy. Conjugate transpose relates the two matrix subspaces. -/
def OppositeRootMatricesStatement : Prop :=
  ∀ {G : Type u} [Group G] {ν : G →* ℂˣ}
    (A : WeilDeligneRepresentation.{0,u,v} ℂ G ν)
    (B : WeilDeligneRepresentation.{0,u,w} ℂ G ν) {n : ℕ}
    (R : A →ₗ[ℂ] Mat n) (S : B →ₗ[ℂ] Mat n),
    Function.Injective R → Function.Injective S →
    (∀ X, X ∈ LinearMap.range R ↔ Xᴴ ∈ LinearMap.range S) →
    (∀ g : G, ∃ (U : (Mat n)ˣ) (outer : Bool),
      (∀ x, R (A.representation g x) = act U outer (R x)) ∧
      (∀ y, S (B.representation g y) = act U outer (S y))) →
    (∃ N : Mat n, (∀ x, R (A.monodromy x) = N * R x - R x * N) ∧
      (∀ y, S (B.monodromy y) = N * S y - S y * N)) →
    Nonempty (WeilDeligneRepresentation.Equiv A.dual B)

end Langlands.Endoscopy.GenericIntertwining
