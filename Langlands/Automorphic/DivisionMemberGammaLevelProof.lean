import Langlands.Automorphic.DivisionMemberGammaLevelReduction
import Langlands.Automorphic.DivisionMemberGammaSplitLevel

/-! # Conductor bounds and fixed vectors for the summands of `L²([G'])` at one place

The theorem `divisionMemberGammaLevel` proves `DivisionMemberGammaLevelStatement` by applying the
reduction `divisionMemberGammaLevelReduction`, which settles the division places, to the
split-place theorem `divisionMemberGammaSplitLevel`. -/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- **DKV B.1.d–e at one place.** At a finite place where `E_w ⊗[E] A` is a division algebra or a
matrix algebra, the orders of the local gamma factors of the irreducible summands of `L²([G'])`
are bounded below, and for every upper bound `N` one open subgroup of `G'(E_w)` fixes a nonzero
vector in every summand whose gamma factor has order at most `N`. -/
theorem divisionMemberGammaLevel : DivisionMemberGammaLevelStatement :=
  divisionMemberGammaLevelReduction divisionMemberGammaSplitLevel

end Langlands.Automorphic.DivisionHeckeClass
