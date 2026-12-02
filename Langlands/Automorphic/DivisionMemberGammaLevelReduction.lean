import Langlands.Automorphic.DivisionMemberGammaLevelStatement
import Langlands.Automorphic.DivisionMemberGammaSplitLevelStatement
import Langlands.Automorphic.DivisionMemberGammaDivisionLevel

/-! # Reduction of the conductor bounds at one place to the split places

The proposition `DivisionMemberGammaLevelStatement` concerns the finite places `w` at which
`E_w ⊗[E] A` is a division algebra or is isomorphic to `M_{r+1}(E_w)`. At the division places it
is the theorem `divisionMemberGammaLevel_of_division` (module
`Langlands.Automorphic.DivisionMemberGammaDivisionLevel`); at the split places it is the
proposition `DivisionMemberGammaSplitLevelStatement`. The theorem
`divisionMemberGammaLevelReduction` proves `DivisionMemberGammaLevelReductionStatement`: the split
case implies the whole proposition, by distinguishing the two cases of the hypothesis on `w`. -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Automorphic.DivisionHeckeClass

/-- The conductor bounds and fixed vectors at the split places imply them at all places where
`E_w ⊗[E] A` is a division algebra or a matrix algebra. -/
def DivisionMemberGammaLevelReductionStatement : Prop :=
  DivisionMemberGammaSplitLevelStatement → DivisionMemberGammaLevelStatement

set_option maxHeartbeats 40000000 in
/-- **Reduction to the split places.** At a division place the conclusion is
`divisionMemberGammaLevel_of_division`; at a split place it is the hypothesis. -/
theorem divisionMemberGammaLevelReduction : DivisionMemberGammaLevelReductionStatement := by
  intro hsplit E _ _ r A _ _ _ hc hr hA hG' w hplace ψ
  rcases hplace with hdiv | hmat
  · exact divisionMemberGammaLevel_of_division E r A hc hr hA hG' w hdiv ψ
  · exact hsplit E r A hc hr hA hG' w hmat ψ

end Langlands.Automorphic.DivisionHeckeClass
