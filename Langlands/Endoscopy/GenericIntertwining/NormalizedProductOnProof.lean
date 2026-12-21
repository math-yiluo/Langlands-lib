import Langlands.Endoscopy.GenericIntertwining.NormalizedProductOnStatement

/-! # Multiplicativity of normalized Weyl operators for a single triple -/

namespace Langlands.Endoscopy.GenericIntertwining

universe u v

/-- The calculation of AGIKMS §A.6 using the same-Levi identities only for the
given triple and the two transports by `a`. -/
theorem normalizedProductOn : NormalizedProductOnStatement.{u, v} := by
  intro G _ _ _ _ V _ _ D E F a b w p π R R' κ₁ κ₂ κ hmult hconj hcoc
  have hleft {Q : LeviParabolic D.M} {Q' : LeviParabolic E.M} (t : a.Transports Q Q')
      (x : Q.toParabolic.sections π) : t.left π κ₁ x = κ₁ • t.left π 1 x := by
    unfold Lift.Transports.left
    rw [one_smul]
    rfl
  unfold Lift.normalizedOperator Lift.Transports.normalized
  rw [← hmult, hcoc]
  apply DFunLike.ext
  intro f
  have h := DFunLike.congr_fun hconj (R D.toLevi a.pullback f)
  simp only [Representation.IntertwiningMap.comp_apply] at h ⊢
  rw [hleft, h, ← map_smul, ← hleft a.transports_pullback]

end Langlands.Endoscopy.GenericIntertwining
