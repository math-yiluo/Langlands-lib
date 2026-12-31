import Langlands.Endoscopy.Generic.SignedTrace
import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-! # The signed twisted norm over an algebraically closed extension -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped TensorProduct

/-- Extend the signed twist to the units of the scalar extension. For any
such extension given by the base-changed adjoint, a separable norm polynomial
classifies the geometric twisted conjugacy class among rational points. -/
def SignedGeometricNormStatement : Prop :=
  ∀ {F E K : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    [Field K] [Algebra F K] [CharZero K] [IsAlgClosed K]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ),
    let A := K ⊗[F] Matrix (Fin n) (Fin n) E
    let j := Units.map (Algebra.TensorProduct.includeRight : Matrix (Fin n) (Fin n) E →ₐ[F] A).toMonoidHom
    let S := (signedAdjoint σ n).baseChange K
    let θ := glTwist σ n hσ
    let extendsAdjoint := fun Θ : MulAut Aˣ => ∀ u : Aˣ, S u.val = ((Θ u)⁻¹).val
    (∃ Θ, extendsAdjoint Θ) ∧ ∀ Θ, extendsAdjoint Θ → Function.Involutive Θ ∧
      (∀ x : GeneralLinear n E, Θ (j x) = j (θ x)) ∧
      ∀ x y : GeneralLinear n E, (x * θ x).val.charpoly.Separable →
        ((∃ p : Aˣ, p⁻¹ * j x * Θ p = j y) ↔
          (x * θ x).val.charpoly = (y * θ y).val.charpoly)

end Langlands.Endoscopy.Generic
