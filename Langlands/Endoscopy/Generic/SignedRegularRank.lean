import Langlands.Endoscopy.Generic.SignedAdjointDiscriminant
import Langlands.Endoscopy.Generic.SignedShift
import Mathlib.FieldTheory.Separable

/-! # Regular twisted norms and the rank at the opposite shift -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace

/-- The Lie centralizer has the shift dimension at a point with separable
characteristic polynomial. In the signed exponential chart this regularity
is detected by the twisted norm and gives the twisted fixed dimension. -/
def SignedRegularRankStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (d : T → Module.End F T) (z : T),
    Function.Injective i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ x u, i (d x u) = i x * i u - i u * i x) → i z = oppositeUnitShift (n+1) E →
    let θ := glTwist σ (n+1) hσ
    let r := Module.finrank F (d z).ker
    (∀ x, (i x).charpoly.Separable → Module.finrank F (d x).ker = r) ∧
    ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ ∀ (x : T) (t : Fˣ), t ^ 2 • x ∈ U →
      ∀ y p : GeneralLinear (n+1) E,
        let g := p⁻¹ * y * θ p
        θ g = g → g.val = exp (i (t ^ 2 • x)) →
        let A := signedTangentAction σ hσ y
        ((y * θ y).val.charpoly.Separable ↔ (i x).charpoly.Separable) ∧
        Module.finrank F (LinearMap.ker (1 - A.toLinearMap)) = Module.finrank F (d x).ker ∧
        ((y * θ y).val.charpoly.Separable → Module.finrank F (LinearMap.ker (1 - A.toLinearMap)) = r)

end Langlands.Endoscopy.Generic
