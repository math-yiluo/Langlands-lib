import Langlands.Endoscopy.Generic.SignedShift

/-! # Similitudes of the signed shift and their rational orbit invariant -/

noncomputable section
namespace Langlands.Endoscopy.Generic

/-- A skew matrix of maximal nilpotence index is a similitude conjugate of
the shift. The multiplier modulo involution norms detects conjugacy under
the fixed group. The square of each similitude acts by an inner automorphism. -/
def SignedSimilitudeStatement : Prop :=
  ∀ {F E : Type} [Field F] [CharZero F] [Field E] [Algebra F E] [FiniteDimensional F E]
    (σ : E ≃ₐ[F] E) (hσ : σ * σ = 1) (n : ℕ),
    let M := Matrix (Fin (n+1)) (Fin (n+1)) E
    let G := GeneralLinear (n+1) E
    let S := signedAdjoint σ (n+1)
    let θ := glTwist σ (n+1) hσ
    let Z := oppositeUnitShift (n+1) E
    (∀ X : M, S X = -X → X ^ (n+1) = 0 → X ^ n ≠ 0 →
      ∃ (P : G) (c : E), c ≠ 0 ∧ σ c = c ∧ S P.val * P.val = c • (1 : M) ∧
        X * P.val = P.val * Z) ∧
    ∀ (P : G) (c : E), c ≠ 0 → S P.val * P.val = c • (1 : M) →
      (∃ u : G, θ u = u ∧ u.val = c⁻¹ • (P * P).val) ∧
      ∀ (Q : G) (d : E), d ≠ 0 → S Q.val * Q.val = d • (1 : M) →
      ∀ X Y : M, X * P.val = P.val * Z → Y * Q.val = Q.val * Z →
      ((∃ g : G, θ g = g ∧ g.val * X = Y * g.val) ↔
        ∃ a : E, a ≠ 0 ∧ c = σ a * a * d)

end Langlands.Endoscopy.Generic
