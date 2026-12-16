import Langlands.GroupScheme.Loop.Lattice
import Mathlib.RingTheory.Flat.Rank
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # The punctured frame and change of lattice coefficients -/

universe u

open scoped TensorProduct

namespace Langlands.GroupScheme.Loop

/-- The punctured frame trivializes the scalar extension and determines the rank. -/
def LatticeFrameStatement : Prop :=
  ∀ {r : ℕ} {A : Type u} [CommRing A] (L : Lattice r A),
    (∀ p, Module.rankAtStalk (R := PowerSeries A) L.val p = r) ∧
    ∃ e : LaurentSeries A ⊗[PowerSeries A] L.val ≃ₗ[LaurentSeries A] Columns r A,
      ∀ x : L.val, e (1 ⊗ₜ[PowerSeries A] x) = x.val

end Langlands.GroupScheme.Loop
