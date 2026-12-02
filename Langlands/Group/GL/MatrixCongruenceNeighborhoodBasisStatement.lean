import Langlands.Group.GL.Basic
import Mathlib.NumberTheory.LocalField.Basic
import Mathlib.Topology.Algebra.Group.Matrix

/-! # The matrix congruence neighborhood basis -/

open Topology
open scoped ValuativeRel

universe u

namespace Langlands.GeneralLinear

/-- At each positive depth `r`, the invertible matrices whose entries differ from
those of the identity by elements of the `r`-th power of the maximal ideal form a
compact open subgroup, and these sets form a basis of neighborhoods of the
identity. -/
def MatrixCongruenceNeighborhoodBasisStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ),
    let K : ℕ+ → Set (GeneralLinear n F) := fun r =>
      {A | ∀ i j : Fin n, ∃ x : ↥𝒪[F], x ∈ (IsLocalRing.maximalIdeal ↥𝒪[F]) ^ (r : ℕ) ∧
        (x : F) = (A : Matrix (Fin n) (Fin n) F) i j - (1 : Matrix (Fin n) (Fin n) F) i j}
    (∀ r : ℕ+, ∃ H : Subgroup (GeneralLinear n F),
      (H : Set (GeneralLinear n F)) = K r ∧ IsCompact (K r) ∧ IsOpen (K r)) ∧
    (𝓝 (1 : GeneralLinear n F)).HasBasis (fun _ : ℕ+ => True) K

end Langlands.GeneralLinear
