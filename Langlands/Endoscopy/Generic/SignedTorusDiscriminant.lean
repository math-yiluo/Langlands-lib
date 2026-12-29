import Langlands.Endoscopy.Generic.SignedRegularRank
import Langlands.Endoscopy.Generic.FullTorusDiscriminant

/-! # Full torus discriminant in a signed exponential chart -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace Weighted Tempered.DirectProduct MeasureTheory

/-- The ratio between the two square-root discriminants is constant near
zero on the regular locus, with exponent given by the triangular splitting. -/
def SignedTorusDiscriminantStatement : Prop :=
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
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    let k := Module.finrank F Y - Module.finrank F X
    let τ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ k
    ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ ∀ (x : T) (t : Fˣ), t ^ 2 • x ∈ U →
      ∀ y p : GeneralLinear (n+1) E,
        let g := p⁻¹ * y * θ p
        θ g = g → g.val = exp (i (t ^ 2 • x)) → (i x).charpoly.Separable →
        let A := signedTangentAction σ hσ y
        Module.finrank F (squareFixed A) - Module.finrank F (LinearMap.ker (1 - A.toLinearMap)) = k ∧
          ∀ L : LieQuotient F, FullTorusMatrix A L →
            (twistedDiscriminantFactor F A : ℂ) = (Real.sqrt τ : ℂ) * L.root ∧
            L.root ≠ 0 ∧ 0 < twistedDiscriminantFactor F A

end Langlands.Endoscopy.Generic
