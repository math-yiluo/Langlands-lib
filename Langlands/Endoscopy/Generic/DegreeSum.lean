import Mathlib.LinearAlgebra.BilinearForm.Properties
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.Quotient.Basic

/-! # Orbit dimension from dilation degrees on the radical -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- When an isometry scales an alternating form by one quarter, the dimension
of its nondegenerate quotient is the total exponent of two on its radical. -/
def DegreeSumStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F]
    {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (β B : LinearMap.BilinForm F V) (T : V →ₗ[F] V)
    {m : ℕ} (v : Fin m → V) (k : Fin m → ℕ),
    β.Nondegenerate → B.IsAlt → (∀ y z, β (T y) (T z) = β y z) →
    (∀ y z, (2 : F) ^ 2 * B (T y) (T z) = B y z) →
    LinearIndependent F v → Submodule.span F (Set.range v) = B.ker →
    (∀ j, T (v j) = (2 : F) ^ (2 * k j) • v j) →
    Module.finrank F (V ⧸ B.ker) = ∑ j, 2 * k j

end Langlands.Endoscopy.Generic
