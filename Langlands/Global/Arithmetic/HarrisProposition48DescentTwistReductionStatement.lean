import Langlands.Global.Arithmetic.HarrisProposition48DescentMultiplicityReduction

/-!
# The twist of a descent to the hypotheses of Theorem 1.2, from cyclic stable descent

A statement only. It reduces the named input
`Proposition48DescentTheorem12TwistStatement` of the descent step of Harris (1998),
Proposition 4.8, in the form with Theorem 1.2 with multiplicity, to the totally complex
cyclic stable descent `CyclicStableDescentTCStatement` (Arthur–Clozel, Lemma III.6.3),
which the descent step already takes as a premise. The argument is Harris (1998), proof of
Lemma 1.6: the conjugate contragredient of a descent `S₀` is a descent of the same
conjugate self-dual class, so it is `S₀ ⊗ (η^k ∘ det)` for a character `η` with norm
kernel `D`; `η^k` comes from a finite character of the maximal totally real subfield,
which extends to a finite character `α` with `α · (α ∘ c) = η^k`, and `S₀ ⊗ (α ∘ det)` is
conjugate self-dual. A twist by a finite-order character keeps regular highest weight
and supercuspidal components.

Nothing is proved here.
-/

noncomputable section

universe uF uV

set_option autoImplicit false

namespace Langlands.Global.Harris

open Langlands.Automorphic.Unramified

/-- The totally complex cyclic stable descent (Arthur–Clozel, Lemma III.6.3) implies the
named input `Proposition48DescentTheorem12TwistStatement`: a cyclic descent of a stable,
conjugate self-dual Mackey constituent, all of whose descents have regular highest weight
and a supercuspidal component at the auxiliary place, has a determinant twist that is
conjugate self-dual, of regular highest weight and supercuspidal at the auxiliary
place. -/
def Proposition48DescentTheorem12TwistReductionStatement : Prop :=
  CyclicStableDescentTCStatement.{0, 0, uV, uV} →
  Proposition48DescentTheorem12TwistStatement.{uF, uV}

end Langlands.Global.Harris
