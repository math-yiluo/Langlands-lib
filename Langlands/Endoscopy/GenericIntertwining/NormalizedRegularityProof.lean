import Langlands.Endoscopy.GenericIntertwining.NormalizedRegularityStatement

/-! # Proof of `NormalizedRegularityStatement` -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

/-- The value of the normalized operator at `g` is `κ(s)` times the value of the
same-Levi operator at `x̃⁻¹ g`, so each coefficient is a product of two functions
analytic at `s₀`. -/
theorem normalizedRegularity : NormalizedRegularityStatement.{u, v, w} := by
  intro G _ _ _ _ V _ _ Λ _ _ K D E x π R κ s₀ hκ hR f hf g ℓ
  have key : ∀ s, E.eval (x.act (π s)) (x.normalizedOperator (π s) (R s) (κ s) (f s)) g =
      κ s • x.pullback.toParabolic.eval (π s) (R s D.toLevi x.pullback (f s))
        (x.rep⁻¹ * g) := fun _ => rfl
  simp_rw [key, map_smul, smul_eq_mul]
  exact hκ.mul (hR f hf (x.rep⁻¹ * g) ℓ)

end Langlands.Endoscopy.GenericIntertwining
