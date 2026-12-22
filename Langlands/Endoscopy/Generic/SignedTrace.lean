import Langlands.Endoscopy.Generic.SignedDescent
import Mathlib.RingTheory.Trace.Basic
import Mathlib.LinearAlgebra.BilinearForm.Properties

/-! # The trace form for the signed adjoint -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open scoped _root_.Matrix

/-- Product trace on the ambient matrix algebra, with field trace to the base. -/
def signedTraceForm (F E : Type) [Field F] [Field E] [Algebra F E] (n : ℕ) :
    LinearMap.BilinForm F (Matrix (Fin n) (Fin n) E) :=
  LinearMap.mk₂ F (fun X Y => Algebra.trace F E (Matrix.trace (X * Y)))
    (by intros; simp [Matrix.add_mul]) (by intros; simp)
    (by intros; simp [Matrix.mul_add]) (by intros; simp)

/-- The signed adjoint is an involutive anti-automorphism, isometric for the
nondegenerate product trace. The two eigenspaces are orthogonal. -/
def SignedTraceStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ),
    let S := signedAdjoint σ n
    let B := signedTraceForm F E n
    S 1 = 1 ∧ (∀ X Y, S (X * Y) = S Y * S X) ∧ Function.Involutive S ∧
    (∀ X, S Xᵀ = (S X)ᵀ) ∧ (∀ g : GeneralLinear n E, S g.val = ((glTwist σ n hσ g)⁻¹).val) ∧
    B.IsSymm ∧ B.Nondegenerate ∧ (∀ X Y, B (S X) (S Y) = B X Y) ∧
    (∀ X Y, S X = X → S Y = -Y → B X Y = 0) ∧
    ∀ Z X Y, B (Z * X - X * Z) Y = B Z (X * Y - Y * X)

end Langlands.Endoscopy.Generic
