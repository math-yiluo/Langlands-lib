import Langlands.Shimura.Unitary.HarrisDistinguishedCompactFactor
import Langlands.Shimura.Unitary.HarrisUnitaryArchimedeanPair
import Langlands.Shimura.Unitary.HarrisUnitaryPair

/-! # The norm-one compact group in stabilizer and block coordinates -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura

variable (n : ℕ) (I : Type*) [DecidableEq I] (d : I)

/-- The norm-one pullback of the Harris stabilizer is the block-diagonal subgroup. -/
theorem harrisUnitaryCompact_eq : harrisUnitaryCompact n I d = harrisUnitaryK n I d := by
  ext g
  constructor
  · intro hg
    exact harrisKInfinity_commute n I d hg
  · intro hg
    exact mem_harrisKInfinity_of_commute d (harrisUnitaryK_commute n I d hg)

/-- The continuous group identification of the two presentations of the norm-one
compact subgroup is the identity on the underlying matrices. -/
def harrisUnitaryCompactComparison : harrisUnitaryCompact n I d ≃ₜ* harrisUnitaryK n I d where
  toMulEquiv := MulEquiv.subgroupCongr (harrisUnitaryCompact_eq n I d)
  continuous_toFun := continuous_subtype_val.subtype_mk _
  continuous_invFun := continuous_subtype_val.subtype_mk _

omit [DecidableEq I] in
/-- Their compact Lie subalgebras also impose the same block equation. -/
theorem harrisUnitaryCompactLie_eq :
    harrisUnitaryCompactLie n I d = harrisUnitaryKAlgebra n I d :=
  SetLike.ext fun _ => Iff.rfl

/-- The adjoint actions in both pair models agree because both are matrix conjugation. -/
theorem harrisUnitaryStabilizer_adjoint_eq :
    HarrisUnitaryGroup.adjoint n I d = harrisUnitaryAd n I d := by
  apply MonoidHom.ext
  intro g
  apply LinearMap.ext
  intro X
  rw [HarrisUnitaryGroup.adjoint_apply, harrisUnitaryAd_apply]
  rfl

end Langlands.Shimura
