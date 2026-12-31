import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Residue conditions and independent directions on the disc -/

universe u
namespace Langlands.Ngo.Local

/-- A basis for an enlargement of the scaled inverse image of a residue
subspace, with the determinant order of the smaller lattice and an index
bound for independent directions modulo it. -/
def DiscFlagLatticeStatement : Prop :=
  ∀ {K : Type u} [Field K] {n : ℕ} (W : Submodule K (Fin n → K))
    (U : Submodule (PowerSeries K) (Fin n → PowerSeries K)) (h : ℕ),
    let t := (PowerSeries.X : PowerSeries K)
    let N := Module.finrank K ((Fin n → K) ⧸ W)
    (∀ x : Fin n → PowerSeries K, PowerSeries.constantCoeff ∘ x ∈ W → t ^ h • x ∈ U) →
    ∃ P L : Matrix (Fin n) (Fin n) (PowerSeries K),
      Function.Injective P.mulVecLin ∧ LinearMap.range P.mulVecLin = U ∧
      (∀ y, y ∈ LinearMap.range (P * L).mulVecLin ↔
        ∃ x : Fin n → PowerSeries K, PowerSeries.constantCoeff ∘ x ∈ W ∧ t ^ h • x = y) ∧
      Associated (P * L).det (t ^ (h * n + N)) ∧
      ∀ {s : ℕ} (v : (Fin s → K) →ₗ[K] (Fin n → PowerSeries K)),
        (∀ a, v a ∈ U) →
        (∀ a x, PowerSeries.constantCoeff ∘ x ∈ W → t ^ h • x = v a → a = 0) →
        s ≤ Module.finrank K ((Fin n → PowerSeries K) ⧸ LinearMap.range L.mulVecLin)

end Langlands.Ngo.Local
