import Langlands.Endoscopy.TwistedConjugacy

namespace Langlands.Endoscopy.TwistedConjugacy

/-- Rational conjugacy of endpoints preserves the invariant. The change of
transporter is given by a left centralizer factor and a right rational factor. -/
theorem transporterChange : TransporterChangeStatement := by
  intro Γ G X _ _ _ _ D x y r h
  change D.space.conj r.val (D.space.conj x.val D.base) = D.space.conj y.val D.base at h
  rw [← D.space.conj_mul] at h
  let c : D.centralizer := ⟨y.val * (x.val * r.val)⁻¹, by
    change D.space.conj (y.val * (x.val * r.val)⁻¹) D.base = D.base
    rw [D.space.conj_mul, ← h, ← D.space.conj_mul, mul_inv_cancel]
    exact D.centralizer.one_mem⟩
  have hy : y.val = c.val * x.val * r.val := by
    rw [mul_assoc]
    exact (inv_mul_cancel_right y.val (x.val * r.val)).symm
  have hz (σ : Γ) : (D.transporterCocycle y).val σ =
      c * (D.transporterCocycle x).val σ * (σ • c)⁻¹ := by
    apply Subtype.ext
    change y.val * (σ • y.val)⁻¹ = c.val * (x.val * (σ • x.val)⁻¹) * (σ • c.val)⁻¹
    rw [hy, smul_mul', smul_mul', r.property σ]
    group
  refine ⟨⟨c, hy, hz⟩, ?_⟩
  apply Subtype.ext
  apply Quotient.sound
  refine ⟨c⁻¹, fun σ => ?_⟩
  rw [inv_inv, smul_inv']
  exact hz σ

end Langlands.Endoscopy.TwistedConjugacy
