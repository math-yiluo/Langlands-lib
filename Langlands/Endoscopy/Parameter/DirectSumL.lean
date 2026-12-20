import Langlands.Endoscopy.Parameter.LocalGL
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Reindex

/-! # Direct sums of local Langlands representations in an enumerated basis -/

namespace Langlands.Endoscopy.Parameter
universe u

/-- Finite block-diagonal sums again define L-representations for any identification
of the block coordinates with the coordinates of the total space. -/
def DirectSumLStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {k : LocalKind} {r N : ℕ}
    {n : Fin r → ℕ} (φ : ∀ i, LRep k W (n i)) (e : (Σ i, Fin (n i)) ≃ Fin N),
    ∃ Φ : LRep k W N, ∀ t, (Φ.val t).val = Matrix.reindex e e
      (Matrix.blockDiagonal' fun i => ((φ i).val t).val)

end Langlands.Endoscopy.Parameter
