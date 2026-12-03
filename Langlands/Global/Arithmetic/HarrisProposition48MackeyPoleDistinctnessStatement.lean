import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchStatement

/-! # Supercuspidal Mackey distinctness under the exact-stabilizer condition -/

set_option autoImplicit false

universe uF uV

namespace Langlands.Global.Harris

/-- In a valid auxiliary exact-stabilizer problem, supercuspidal Mackey components
of distinct double cosets are nonisomorphic at the place above the auxiliary place. -/
def Proposition48ExactStabilizerSupercuspidalMackeyDistinctnessStatement : Prop :=
  ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
    Q.IsAuxiliaryExactStabilizerValid →
      Q.HasDistinctSupercuspidalMackeyComponents.{uF, uV} D

end Langlands.Global.Harris
