import Langlands.Endoscopy.TwistedConjugacy

/-! # Reconstructing a rational point of a twisted orbit -/

namespace Langlands.Endoscopy.TwistedConjugacy

universe u v w

/-- Every ambient trivialization of a centralizer cocycle gives a rational
endpoint whose transporter realizes that very cocycle. -/
theorem reconstruction : ReconstructionStatement.{u,v,w} := by
  intro Γ G X _ _ _ _ D z
  constructor
  · change Quotient.mk (cohomologySetoid Γ G) (D.includeCocycle z) = neutral Γ G ↔ _
    rw [neutral, Quotient.eq]
    change (∃ x : G, ∀ σ : Γ, 1 = x⁻¹ * (z.val σ).val * σ • x) ↔ _
    apply exists_congr
    intro x
    apply forall_congr'
    intro σ
    rw [mul_assoc, eq_inv_mul_iff_mul_eq, mul_one, eq_mul_inv_iff_mul_eq, eq_comm]
  · intro x hx
    have fixed : D.space.conj x D.base ∈ MulAction.fixedPoints Γ X := by
      intro σ
      have hc : D.space.conj (z.val σ).val D.base = D.base := (z.val σ).property
      calc
        σ • D.space.conj x D.base = D.space.conj (σ • x) D.base := D.smul_conj σ x
        _ = D.space.conj ((z.val σ).val * σ • x) D.base := by rw [D.space.conj_mul, hc]
        _ = D.space.conj x D.base := by rw [eq_mul_inv_iff_mul_eq.mp (hx σ)]
    refine ⟨fixed, Subtype.ext ?_⟩
    funext σ
    exact Subtype.ext (hx σ).symm

end Langlands.Endoscopy.TwistedConjugacy
