import Mathlib.Algebra.Algebra.Subalgebra.Centralizer
import Mathlib.RingTheory.Flat.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # Transporting the centralizer of the field action -/

noncomputable section

set_option autoImplicit false

open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- An injective comparison whose range contains the centralizer of the
Frobenius element compares the centralizers of the whole field. -/
def VirtualFieldCentralizerStatement {L M R S : Type} [Field L] [Algebra ℚ L]
    [Field M] [Algebra ℚ M] [Ring R] [Algebra ℚ R] [Ring S] [Algebra L S]
    (ρ : M →ₐ[ℚ] R) (g : M) (ψ : L ⊗[ℚ] R →ₐ[L] S) : Prop :=
  let C := Subalgebra.centralizer ℚ (Set.range ρ)
  let f := fun a => ψ ((1 : L) ⊗ₜ[ℚ] ρ a)
  Function.Injective ψ → (∀ y : S, Commute y (f g) → y ∈ ψ.range) →
  ∃ e : L ⊗[ℚ] C ≃ₐ[L] Subalgebra.centralizer L (Set.range f),
    ∀ (c : L) (x : C), (e (c ⊗ₜ[ℚ] x)).val = ψ (c ⊗ₜ[ℚ] x.val)

end Langlands.Shimura.PEL.KottwitzPointCount
