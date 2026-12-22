import Langlands.Endoscopy.Classical.ReflectionSquare

/-! # Triangular coordinates for the classical blocks -/

namespace Langlands.Endoscopy.GenericIntertwining

open Parameter ClassicalReflection

universe u

namespace ArtinBlocks

/-- A triangularization indexed by an arbitrary finite set of labels. -/
def IndexedDiagonal {n : ℕ} {ι : Type} (A : ComplexGL n) (d : ι → ℂ) : Prop :=
  ∃ (f : Fin n ≃ ι) (C U : ComplexGL n), A = C * U * C⁻¹ ∧ U.val.IsUpperTriangular ∧
    ∀ i, U.val i i = d (f i)

/-- Independent entries of a signed square, including the diagonal for sign one. -/
abbrev SquareIndex (n : ℕ) (δ : ℂ) :=
  {a : Fin n × Fin n // a.1 < a.2 ∨ (a.1 = a.2 ∧ δ = 1)}

end ArtinBlocks

open ArtinBlocks

/-- Diagonals at a common element of the nonarchimedean parameter group,
for the opposite standard block and the two types of adjoint blocks. -/
def ClassicalBlockDiagonalsStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {m : ℕ}
    (x : LSource .nonarchimedean W) (X : LRep .nonarchimedean W m) (C U : ComplexGL m),
    X.val x = C * U * C⁻¹ → U.val.IsUpperTriangular →
    (∀ Z : LRep .nonarchimedean W m, lClassOf Z = lClassOf (dualL X) →
      IndexedDiagonal (Z.val x) (fun i : Fin m => (U.val i i)⁻¹)) ∧
    (∀ {n : ℕ} (Y : LRep .nonarchimedean W n) (D V : ComplexGL n),
      Y.val x = D * V * D⁻¹ → V.val.IsUpperTriangular →
      IndexedDiagonal ((mixedL X Y).val x)
        (fun a : Fin m × Fin n => U.val a.1 a.1 * (V.val a.2 a.2)⁻¹)) ∧
    ∀ δ : ℂ, δ * δ = 1 →
      IndexedDiagonal ((squareL δ X).val x)
        (fun a : SquareIndex m δ => U.val a.val.1 a.val.1 * U.val a.val.2 a.val.2)

end Langlands.Endoscopy.GenericIntertwining
