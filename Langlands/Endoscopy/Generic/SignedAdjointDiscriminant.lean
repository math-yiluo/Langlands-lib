import Langlands.Endoscopy.Generic.SignedSplitting
import Langlands.Endoscopy.Generic.SignedTraceProof
import Langlands.Endoscopy.Tempered.GermDilationStatement
import Langlands.Endoscopy.Weighted.TwistedUnitIntegral
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Mathlib.Analysis.Normed.Algebra.Exponential

/-! # Square-root discriminant of a signed twisted representative -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace Weighted Tempered MeasureTheory
open scoped _root_.Topology

/-- The twisted tangent action at `y`, given by the negative signed adjoint
followed by conjugation by `y`. -/
def signedTangentAction {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E]
    [FiniteDimensional F E] (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) {n : ℕ}
    (y : GeneralLinear n E) : Matrix (Fin n) (Fin n) E ≃ₗ[F] Matrix (Fin n) (Fin n) E :=
  let S := LinearEquiv.ofBijective (signedAdjoint σ n) (signedTrace σ hσ n).2.2.1.bijective
  (S.trans (LinearEquiv.neg F)).trans
    (MulSemiringAction.toAlgEquiv F _ (ConjAct.toConjAct y)).toLinearEquiv

set_option maxHeartbeats 800000 in
/-- The fixed space and normalized discriminant at a twisted representative
near the fixed exponential chart, with the moving modulus from the two
triangular summands. -/
def SignedAdjointDiscriminantStatement : Prop :=
  ∀ {F : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [CompleteSpace F] [IsUltrametricDist F]
    {E : Type} [NontriviallyNormedField E] [CompleteSpace E] [NormedAlgebra F E]
    [FiniteDimensional F E] [IsUltrametricDist E]
    {T : Type} [NormedAddCommGroup T] [NormedSpace F T] [FiniteDimensional F T]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    (i : T →ₗ[F] Matrix (Fin (n+1)) (Fin (n+1)) E) (d : T → Module.End F T),
    Function.Injective i → (∀ v, v ∈ Set.range i ↔ signedAdjoint σ (n+1) v = -v) →
    (∀ x z, i (d x z) = i x * i z - i z * i x) →
    let θ := glTwist σ (n+1) hσ
    let X := signedMovingUpper σ (n+1)
    let Y := signedMovingLower σ (n+1)
    let δ := (distribHaarChar F (Units.mk0 (2 : F) two_ne_zero) : ℝ) ^ Module.finrank F (X × Y)
    ∃ U : Set T, IsOpen U ∧ 0 ∈ U ∧ ∀ (x : T) (t : Fˣ), t ^ 2 • x ∈ U →
      ∀ y p : GeneralLinear (n+1) E,
        let g := p⁻¹ * y * θ p
        θ g = g → g.val = exp (i (t ^ 2 • x)) →
        let A := signedTangentAction σ hσ y
        (∀ z, A z = z ↔ ∃ u, d x u = 0 ∧ p.val * i u * (p⁻¹).val = z) ∧
        (twistedDiscriminantFactor F A : ℂ) = (Real.sqrt δ : ℂ) *
          dilationRadius t ^ Module.finrank F (T ⧸ (d x).ker) *
          (Real.sqrt (LocalField.residueNormalizedAbsoluteValue F (detModuloKernel (d x))) : ℂ)

end Langlands.Endoscopy.Generic
