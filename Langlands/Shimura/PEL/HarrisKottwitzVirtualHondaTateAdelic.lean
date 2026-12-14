import Langlands.Global.PrimeToFiniteAdeleCoordinates

/-! # Assembling local regular field modules away from one prime -/
noncomputable section
set_option autoImplicit false
open NumberField Langlands.Global Langlands.Global.PrimeToFiniteAdeleCoordinates
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount
private local instance (q : Nat.Primes) : Fact q.val.Prime := ⟨q.property⟩


/-- A field action on a free away adelic module of the field degree
is regular if its local quotients at all retained places are regular. -/
def VirtualAdelicFieldStatement {p : ℕ} {M V : Type} [Field M] [NumberField M]
    [AddCommGroup V] [Module ℚ V] [Module (PrimeToFiniteAdeles p) V]
    [IsScalarTower ℚ (PrimeToFiniteAdeles p) V]
    (ρ : M →ₐ[ℚ] Module.End (PrimeToFiniteAdeles p) V) : Prop :=
  Nonempty ((PrimeToFiniteAdeles p ⊗[ℚ] M) ≃ₗ[PrimeToFiniteAdeles p] V) →
  (∀ w : PrimeToFinitePlace p, ∃ π : V →ₗ[ℚ] (ℚ_[placePrime p w] ⊗[ℚ] M),
    Function.Surjective π ∧ (∀ (a : PrimeToFiniteAdeles p) x, π (a • x) = padicEval p w a • π x) ∧
    ∀ t x, π (ρ t x) = ((1 : ℚ_[placePrime p w]) ⊗ₜ[ℚ] t) * π x) →
  ∃ e : (PrimeToFiniteAdeles p ⊗[ℚ] M) ≃ₗ[PrimeToFiniteAdeles p] V,
    ∀ t x, ρ t (e x) = e (((1 : PrimeToFiniteAdeles p) ⊗ₜ[ℚ] t) * x)

end Langlands.Shimura.PEL.KottwitzPointCount
