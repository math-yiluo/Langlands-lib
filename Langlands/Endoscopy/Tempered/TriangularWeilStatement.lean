import Langlands.Endoscopy.Tempered.WeilTransferStatement
import Mathlib.LinearAlgebra.PerfectPairing.Basic

noncomputable section

namespace Langlands.Endoscopy.Tempered
open HarmonicAnalysis Theta

namespace Triangular
variable {F T U W V : Type} [Field F]
  [AddCommGroup T] [Module F T] [AddCommGroup U] [Module F U]
  [AddCommGroup W] [Module F W] [AddCommGroup V] [Module F V]

/-- Restrict a form to the first summand of a triangular decomposition. -/
def toralPart (β : LinearMap.BilinForm F V) (e : (T × U × W) ≃ₗ[F] V) :
    LinearMap.BilinForm F T :=
  let i := e.toLinearMap.comp (LinearMap.inl F T (U × W))
  β.compl₁₂ i i

/-- Pair the two opposite nilpotent subspaces. -/
def crossPair (β : LinearMap.BilinForm F V) (e : (T × U × W) ≃ₗ[F] V) :
    U →ₗ[F] W →ₗ[F] F :=
  let i := e.toLinearMap.comp (LinearMap.inr F T (U × W))
  β.compl₁₂ (i.comp (LinearMap.inl F U W)) (i.comp (LinearMap.inr F U W))

end Triangular
open Triangular

/-- Reduction to the minimal Levi by cancelling the opposite nilpotent spaces. -/
def TriangularWeilStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {T U W V : Type}
    [AddCommGroup T] [Module F T] [FiniteDimensional F T] [TopologicalSpace T]
    [IsModuleTopology F T]
    [AddCommGroup U] [Module F U] [FiniteDimensional F U]
    [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V] [TopologicalSpace V]
    [IsModuleTopology F V]
    (β : LinearMap.BilinForm F V) (e : (T × U × W) ≃ₗ[F] V),
    β.IsSymm → β.SeparatingLeft →
    (∀ u t y, β (e (0, u, 0)) (e (t, y, 0)) = 0) →
    (∀ w t z, β (e (0, 0, w)) (e (t, 0, z)) = 0) →
    (crossPair β e).IsPerfPair ∧ (toralPart β e).SeparatingLeft ∧
    weilIndex (halfDiagonal ψ β) = weilIndex (halfDiagonal ψ (toralPart β e))

end Langlands.Endoscopy.Tempered
