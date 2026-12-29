import Langlands.Endoscopy.Generic.SignedTorusDiscriminant
import Langlands.Endoscopy.Generic.BifactorDescent

/-! # Signed row weights from absolute Whittaker factors -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace Weighted Tempered.DirectProduct MeasureTheory SimultaneousTransfer
universe v

set_option maxHeartbeats 1000000 in
/-- Compare the weight equation with the leading phase, keeping track of
both the factor multiplying a target-normalized absolute factor and the
centralizer volume relative to the Lie measure. -/
def SignedFactorWeightsStatement : Prop :=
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
    ∃ (U : Set T) (V : ∀ C : RootChart F, Set C.K) (W : ∀ Q : PairingChart.{0,v} F, Set Q.T),
      (IsOpen U ∧ 0 ∈ U) ∧ (∀ C, IsOpen (V C) ∧ 0 ∈ V C) ∧
      (∀ Q, IsOpen (W Q) ∧ Q.a ∈ W Q) ∧
      ∀ (x : T) (t : Fˣ), t ^ 2 • x ∈ U → ∀ y p : GeneralLinear (n+1) E,
        let g := p⁻¹ * y * θ p
        θ g = g → g.val = exp (i (t ^ 2 • x)) → (i x).charpoly.Separable →
        let A := signedTangentAction σ hσ y
        let Δ := (twistedDiscriminantFactor F A : ℂ)
        ∀ (P : Pieces F) (ε : Epsilon F) (D : WhittakerData F)
          (M : RootCoordinates P.roots) (I J : PairingChart.{0,v} F),
          FullTorusMatrix A P.sourceLie → M.Displays V t →
          I.Displays W P.splitting → J.Displays W P.inv →
          ∃ h : M.Regular, let L := M.product h * I.value * J.value
            let c := (ε.value D.character : ℂ)
            let R := P.absolute ε D * P.targetLie.root
            Δ ≠ 0 ∧ 0 < τ ∧
            ((∀ j, ProperSpace (M.chart j).K) → I.Liftable → J.Liftable → ‖(L : ℂ)‖ = 1) ∧
            (∀ (a w : ℂ) (m : ℝ),
              a * R = w * (Δ * c * (Real.sqrt τ : ℂ) * (m : ℂ)) ↔
                a * (L : ℂ) = w * (τ : ℂ) * (m : ℂ)) ∧
            (∀ w : ℂ, R = w * (Δ * c * (Real.sqrt τ : ℂ) * (↑(τ⁻¹) : ℂ)) ↔ w = (L : ℂ)) ∧
            (∀ w : ℂ, (τ : ℂ) * R = w * (Δ * c * (Real.sqrt τ : ℂ)) ↔ w = (L : ℂ))

end Langlands.Endoscopy.Generic
