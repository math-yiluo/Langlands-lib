import Langlands.Automorphic.DivisionMemberGammaSplitLevelStatement
import Langlands.Automorphic.SplitSimpleAlgebraGammaLevelStatement

/-! # Reduction of the automorphic split-place bound to the local split-algebra bound -/

namespace Langlands.Automorphic.DivisionHeckeClass

/-- The order bounds and common open subgroup for irreducible admissible representations
of a split algebra imply the corresponding bounds for the automorphic summands at a split place. -/
def DivisionMemberGammaSplitLevelReductionStatement : Prop :=
  SplitSimpleAlgebraGammaLevelStatement → DivisionMemberGammaSplitLevelStatement

end Langlands.Automorphic.DivisionHeckeClass
