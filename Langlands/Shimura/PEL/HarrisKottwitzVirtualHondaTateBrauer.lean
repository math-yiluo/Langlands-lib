import Langlands.Global.CompletionPadic
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.RingTheory.TensorProduct.Maps

/-! # From rational local splittings to a global matrix algebra -/

set_option autoImplicit false
open NumberField
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

/-- Over a totally complex number field, matrix charts over all common
extensions with rational nonarchimedean local fields suffice for splitting. -/
def VirtualBrauerStatement (M C : Type) [Field M] [NumberField M] [IsTotallyComplex M]
    [Ring C] [Nontrivial C] [Algebra M C] : Prop :=
  (∀ (ℓ : ℕ) [Fact ℓ.Prime] (W : Type) [Field W] [Algebra M W] [Algebra ℚ_[ℓ] W],
    ∃ n : ℕ, Nonempty (W ⊗[M] C ≃ₐ[W] Matrix (Fin n) (Fin n) W)) →
  ∃ n : ℕ, 0 < n ∧ Nonempty (C ≃ₐ[M] Matrix (Fin n) (Fin n) M)

end Langlands.Shimura.PEL.KottwitzPointCount
