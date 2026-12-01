import Langlands.Automorphic.Unramified.CyclicPrimeIsobaricBaseChangeTCStatement
import Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement
import Langlands.Global.Arithmetic.HarrisProposition48MultiplicityStatement

/-!
# The singleton branch with Theorem 1.2 with multiplicity from two base-change premises

Statements only, for the singleton branch of the induction of Harris (1998),
Proposition 4.8, in the form that takes Harris's Theorem 1.2 with multiplicity
(`Harris1998Theorem12CuspidalMultiplicityStatement`, after Henniart 2001, §5.5).

* `Proposition48MultiplicitySingletonBranchTCOfBaseChangePremisesStatement`: the totally
  complex unitary isobaric base change of prime cyclic degree (Arthur–Clozel III.4.2(c),
  `CyclicPrimeIsobaricBaseChangeTCStatement`) and the strong cyclic base change on support
  and parameters (derived from Arthur–Clozel III.5.1,
  `CyclicStrongBaseChangeSupportStatement`) imply the unchanged totally complex singleton
  target `Proposition48MultiplicitySingletonBranchTCStatement`.
* `Proposition48MultiplicitySingletonBranchOfBaseChangePremisesStatement`: the same two
  premises imply the unchanged unrestricted singleton target
  `Proposition48MultiplicitySingletonBranchStatement`.

The two premises are the cyclic base-change theorems of Arthur and Clozel that the route of
these targets uses beyond the targets' own premises. Nothing is proved here.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- The totally complex singleton branch with Theorem 1.2 with multiplicity, from two
cyclic base-change premises: the totally complex unitary isobaric base change in prime
degree (Arthur–Clozel III.4.2(c)) and the strong cyclic base change on support and
parameters (derived from Arthur–Clozel III.5.1), at the universes of the target's fields
and carriers. The conclusion is the unchanged target
`Proposition48MultiplicitySingletonBranchTCStatement`. -/
def Proposition48MultiplicitySingletonBranchTCOfBaseChangePremisesStatement : Prop :=
  CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
  CyclicStrongBaseChangeSupportStatement.{0, 0, 0, 0, uV, uV} →
  Proposition48MultiplicitySingletonBranchTCStatement.{uF, uV}

/-- The unrestricted singleton branch with Theorem 1.2 with multiplicity, from the same two
cyclic base-change premises. The conclusion is the unchanged target
`Proposition48MultiplicitySingletonBranchStatement`. -/
def Proposition48MultiplicitySingletonBranchOfBaseChangePremisesStatement : Prop :=
  CyclicPrimeIsobaricBaseChangeTCStatement.{0, 0, uV, uV} →
  CyclicStrongBaseChangeSupportStatement.{0, 0, 0, 0, uV, uV} →
  Proposition48MultiplicitySingletonBranchStatement.{uF, uV}

end Langlands.Global.Harris
