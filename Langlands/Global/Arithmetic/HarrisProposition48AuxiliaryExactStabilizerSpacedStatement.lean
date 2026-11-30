import Langlands.Global.Arithmetic.HarrisProposition48ExactStabilizerData
import Langlands.Global.Arithmetic.HarrisProposition48SpacedData

/-!
# Proposition 4.8 for one-place exact-stabilizer problems with even real degree and spaced weights

Harris (1998), Proposition 4.8 (printed p. 201), stated for the problems of the induction
(`Proposition48Problem`) that are valid at the auxiliary place only, with Harris's condition (4.12)
(proof of Lemma 4.7, p. 204) on the auxiliary local character
(`Proposition48Problem.IsAuxiliaryExactStabilizerValid`), and that have a base field of even real
degree and an inducing character with weights at distance at least two
(`Proposition48Problem.IsSpaced`). The conclusion is the four-part conclusion of the
proposition (`Proposition48Problem.HasSolution`). This file states the proposition and does not
prove it.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

/-- Harris 1998, Proposition 4.8, for one-place exact-stabilizer valid problems with even real
degree and weights at distance at least two: every such problem has a cuspidal class that is a
weak automorphic induction of its character, regular algebraic, conjugate self-dual and
supercuspidal at the auxiliary place. -/
def Proposition48AuxiliaryExactStabilizerSpacedStatement : Prop :=
  ∀ Q : Proposition48Problem.{uF},
    Q.IsAuxiliaryExactStabilizerValid → Q.IsSpaced → Q.HasSolution.{uF, uV}

end Langlands.Global.Harris
