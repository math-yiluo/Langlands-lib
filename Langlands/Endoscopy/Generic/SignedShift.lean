import Langlands.Endoscopy.Generic.SignedDescent

/-! # The opposite shift and the signed adjoint -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- The matrix with ones just below the diagonal and zeros elsewhere. -/
def oppositeUnitShift (n : ℕ) (E : Type) [Field E] : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => if i.val = j.val + 1 then 1 else 0

/-- Projection onto the strictly upper triangular part over the base field. -/
def strictUpperProjection (F E : Type) [Field F] [Field E] [Algebra F E] (n : ℕ) :
    Module.End F (Matrix (Fin n) (Fin n) E) where
  toFun X := Matrix.of fun i j => if i < j then X i j else 0
  map_add' X Y := by ext i j; simp [ite_add_ite]
  map_smul' c X := by ext i j; simp

/-- The opposite shift is skew for the signed adjoint and realizes the
adjacent-entry functional. The strict projection commutes with this adjoint,
annihilates the centralizer and splits the alternating trace pairing. -/
def SignedShiftStatement : Prop :=
  ∀ {F E : Type} [Field F] [Field E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ),
    let Z := oppositeUnitShift (n+1) E
    let P := strictUpperProjection F E (n+1)
    let S := signedAdjoint σ (n+1)
    S Z = -Z ∧ (∀ k : ℕ, Z ^ k = 0 ↔ n + 1 ≤ k) ∧
    (∀ X, Matrix.trace (Z * X) = ∑ i : Fin n, X i.castSucc i.succ) ∧
    (∀ X, P (P X) = P X) ∧ (∀ X, S (P X) = P (S X)) ∧
    (∀ X, Z * X = X * Z → P X = 0) ∧ (∀ X, P X = 0 → Matrix.trace (Z * X) = 0) ∧
    ∀ X Y, Matrix.trace (Z * (P X * Y - Y * P X)) =
      Matrix.trace (Z * (X * (Y - P Y) - (Y - P Y) * X))

end Langlands.Endoscopy.Generic
