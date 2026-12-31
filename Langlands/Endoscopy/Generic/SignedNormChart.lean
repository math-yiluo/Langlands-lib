import Langlands.Endoscopy.Generic.SignedTrace
import Langlands.Endoscopy.SimultaneousTransfer.GeometricNorm

/-! # Support of geometric matching on the signed source -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme SimultaneousTransfer
open scoped _root_.CategoryTheory.MonObj TensorProduct

/-- The rational matrix coordinates extend to geometric points and identify
inverse twisted action on units with the base change of the signed adjoint. -/
def SignedNormCoordinates {F E : Type} [Field F] [Field E] [Algebra F E]
    (σ : E ≃ₐ[F] E) (n : ℕ) {G : GroupScheme (Spec (CommRingCat.of F))}
    (α : G ≅ G) (ρ : GeneralLinear n E ≃* rationalPoints G) : Prop :=
  let K := AlgebraicClosure F
  let A := K ⊗[F] Matrix (Fin n) (Fin n) E
  let j := Units.map (Algebra.TensorProduct.includeRight : Matrix (Fin n) (Fin n) E →ₐ[F] A).toMonoidHom
  let b := GroupScheme.baseChange (toAlgebraicClosure F)
  ∃ κ : Aˣ ≃* rationalPoints (b.obj G),
    (∀ x, baseChangeBasePoint (toAlgebraicClosure F) G (ρ x) = κ (j x)) ∧
    ∀ u : Aˣ, (signedAdjoint σ n).baseChange K u.val =
      ((κ.symm (rationalPoints.mapEquiv (b.mapIso α) (κ u)))⁻¹).val

/-- Given one match with separable signed norm, the full matching fiber is
specified by its norm polynomial. -/
def SignedNormChartStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ)
    {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (α : G ≅ G) (β : H ≅ H) (ρ : GeneralLinear n E ≃* rationalPoints G),
    SignedNormCoordinates σ n α ρ →
    ∀ (N : NormData α β) (δ : rationalPoints H) (x : GeneralLinear n E),
      let θ := glTwist σ n hσ
      N.Related δ (ρ x) → (x * θ x).val.charpoly.Separable → ∀ y : GeneralLinear n E,
        N.Related δ (ρ y) ↔ (y * θ y).val.charpoly = (x * θ x).val.charpoly

end Langlands.Endoscopy.Generic
