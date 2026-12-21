import Langlands.Endoscopy.GenericIntertwining.NormalizedIdentityOnStatement

/-! # Proof of the identity specialization of normalized Weyl operators from `R_{D|D} = 1` -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- For the unit representative and scalar, the diagonal identity at `D` alone
suffices to fix every section pointwise. -/
theorem normalizedIdentityOn : NormalizedIdentityOnStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D x π R hx hR f g
  have hP : x.pullback.P = D.P := by
    ext y
    simp [Lift.pullback, hx]
  have hN : x.pullback.N = D.N := by
    ext y
    simp [Lift.pullback, hx]
  have eval_same : ∀ Q : LeviParabolic D.M, Q.P = D.P → Q.N = D.N →
      Q.toParabolic.eval π (R D.toLevi Q f) g = D.eval π f g := by
    rintro ⟨P, N, s, c⟩ hP' hN'
    simp only at hP' hN'
    subst hP' hN'
    rw [hR]
  show D.eval (x.act π) ((x.transports_pullback.left π 1) (R D.toLevi x.pullback f)) g = _
  refine (Lift.Transports.left_eval x.transports_pullback π 1
    (R D.toLevi x.pullback f) g).trans ?_
  rw [one_smul, hx, inv_one, one_mul]
  exact eval_same _ hP hN

end Langlands.Endoscopy.GenericIntertwining
