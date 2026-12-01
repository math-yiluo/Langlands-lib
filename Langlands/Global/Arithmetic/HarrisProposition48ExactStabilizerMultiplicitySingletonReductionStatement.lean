import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement
import Langlands.Global.Arithmetic.HarrisProposition48RegularHighestWeightStatement

/-!
# Reduction of the restricted exact-stabilizer singleton branch with multiplicity

Statements only. The singleton branch of the induction for Harris (1998),
Proposition 4.8, under condition (4.12), with Harris's Theorem 1.2 with
multiplicity and the restricted supercuspidal descent B5r
(`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement`
and its totally complex form) follows from two named interfaces:

* `Proposition48InducedParameterRegularHighestWeightStatement`: a cuspidal class
  over `Q.E` with the complex-place parameters of the representation induced
  from a spaced, algebraic, conjugate-inverse `Q.ξ` has regular highest weight;
* `Proposition48MultiplicitySingletonDescentSelectionTCStatement`: the descent
  step, which selects, among the cyclic descents of the child's constituent, one
  that weakly induces `Q.ξ`.

The branch's own premises stay premises of the targets. No proof is given here.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

/-- The totally complex form: regular highest weight from the induced
complex-place parameters, and the descent step with Theorem 1.2 with
multiplicity, give
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement`. -/
def Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionTCStatement :
    Prop :=
  Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
  Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchTCStatement.{uF, uV}

/-- The general form: the same two interfaces give
`Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement`.
The descent step is used in its totally complex form, as the base field `Q.E`
of the branch is a CM field. -/
def Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchReductionStatement :
    Prop :=
  Proposition48InducedParameterRegularHighestWeightStatement.{uF} →
  Proposition48MultiplicitySingletonDescentSelectionTCStatement.{uF, uV} →
    Proposition48ExactStabilizerRestrictedMultiplicitySingletonBranchStatement.{uF, uV}

end Langlands.Global.Harris
