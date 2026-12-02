import Langlands.Global.Arithmetic.HarrisProposition48RestrictedCyclicPrimeBranchStatement
import Langlands.Automorphic.Unramified.RestrictedTowerBaseChangeHeckeComponentStatement

/-!
# Distinct supercuspidal Mackey components from restricted B6 and smaller problems

The distinctness of the local components of Mackey constituents of different double cosets
above the auxiliary place, in the form used by the restricted prime branch
(`Proposition48Problem.HasDistinctSupercuspidalMackeyComponents`), from the restricted
tower comparison of Hecke components (`RestrictedTowerBaseChangeHeckeComponentStatement`)
and from solutions of all valid spaced problems of smaller induction degree, in place of
B6, Arthur–Clozel III.4.2(c) and rigidity in
`Proposition48ExactStabilizerDistinctnessStatement`. Proposition definition only.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic Langlands.Automorphic.Unramified

/-- From restricted B6: for a problem `Q` with exact-stabilizer validity and both spacing
clauses such that every valid spaced problem of smaller induction degree has a solution with
induced complex-place parameters, and for every intermediate field `D` of `L/E`, Mackey
constituents over `D` of different double cosets that are supercuspidal above the auxiliary
place and above its complex conjugate have non-isomorphic supercuspidal components above
the auxiliary place. -/
def Proposition48RestrictedCyclicDistinctnessStatement : Prop :=
  RestrictedTowerBaseChangeHeckeComponentStatement.{0, 0, uV, uV} →
    ∀ (Q : Proposition48Problem.{uF}) (D : IntermediateField Q.E Q.L),
      Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced →
      (∀ R : Proposition48Problem.{uF}, R.inductionDegree < Q.inductionDegree →
        R.IsAuxiliaryExactStabilizerValid → R.IsSpaced → R.HasParameterSolution.{uF, uV}) →
      Q.HasDistinctSupercuspidalMackeyComponents.{uF, uV} D

end Langlands.Global.Harris
