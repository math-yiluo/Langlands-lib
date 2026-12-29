import Langlands.Endoscopy.Tempered.WhittakerProductStatement
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral

/-! # The fixed-space and full torus discriminants for an action with regular square -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Weighted Tempered.DirectProduct
universe u v

variable {F : Type u} [Field F] {V : Type v} [AddCommGroup V] [Module F V]

/-- The fixed subspace of the square, the Lie centralizer of the norm in the
application to twisted conjugation. -/
def squareFixed (A : V ≃ₗ[F] V) : Submodule F V :=
  LinearMap.ker (1 - A.toLinearMap ^ 2)

/-- Matrix of the action minus the identity on the quotient by the fixed
space of its square. -/
def FullTorusMatrix (A : V ≃ₗ[F] V) (L : LieQuotient F) : Prop :=
  ∃ e : (V ⧸ squareFixed A) ≃ₗ[F] (L.B → F), ∀ x,
    L.difference.mulVec (e ((squareFixed A).mkQ x)) = e ((squareFixed A).mkQ (A x - x))

/-- The extra factor from the moving torus, including the change of sign
between the two determinant conventions. -/
def FullTorusDiscriminantStatement : Prop :=
  ∀ {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
      [IsNonarchimedeanLocalField K] [CharZero K]
      {W : Type v} [AddCommGroup W] [Module K W] [FiniteDimensional K W]
      (A : W ≃ₗ[K] W) (L : LieQuotient K), FullTorusMatrix A L →
    let d := Module.finrank K (squareFixed A) - Module.finrank K (LinearMap.ker (1 - A.toLinearMap))
    let a := LocalField.residueNormalizedAbsoluteValue K
    twistedDiscriminant K A = 2 ^ d * ((-1) ^ Fintype.card L.B * L.difference.det) ∧
      (twistedDiscriminantFactor K A : ℂ) = (Real.sqrt (a 2 ^ d) : ℂ) * L.root ∧
      L.root ≠ 0 ∧ 0 < twistedDiscriminantFactor K A

end Langlands.Endoscopy.Generic
