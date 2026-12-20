# Jordan reductions from weighted identities of old packets

This is a finite deduction for Proposition 5.1.2 of AGIKMS, following the
case division of §§5.2–5.3. It applies to the entries of `U : B.AubertFamily n`
for either kind of duality. It uses the supplied bases `A : U.Bases` and the
pairings of the original packets in the coordinates of their swaps.

For an entry `e`, `e.jordan A a j` records the base and value at the generator
$j$, with length set to $a(j)$. A `Change` specifies another parameter in the
same bounded family, without paired blocks, and an embedding of its good
indices onto exactly the retained indices of the original parameter. It
identifies their bases and specifies their new lengths. `Retained` asserts
the existence of an actual occurrence there with the required multiset of
Jordan entries, zero paired count and a given drop in rank.

* In `Change.Induces` the map of component groups carries each new generator
  to its original generator. The branching identity is for induction from the
  new packet to the original one. `Branching.exists_source` finds a new
  occurrence with positive coefficient at the chosen original label and the
  restricted character.
* In `Change.Differentiates` the group homomorphism goes in the other direction.
  The weighted identity uses a derivative with nonnegative real parts of its
  coefficients and at least one positive real part on the chosen original
  label. `Branching.exists_target` produces a new occurrence at such a label,
  with character pulling back to the original one.

In each case the character equality gives the values on the retained
generators. The embedding then identifies the multiset, and the positive
coefficient allows the use of the specified rank formula. These arguments
do not require injectivity of either pairing.

`Derivatives.reductions` deduces `U.Reductions A` from these comparisons and
the additional fields of `Derivatives`. The sign of each original label is
assumed to be $(-1)$ to its rank. Removing the paired part changes rank by
the paired count. Removing two equal blocks changes it by their common
length. Their generator values agree by the component relations. In the
distinct case `JordanOrder.derivative_or_reduced` supplies either a shortening
by two, removal of a length-two block with value one, or the reduced case.
The first two operations lower rank by one. Splitting the affected entries
out of the multiset yields the corresponding constructors of `SignData.Step`.
In the last case the parity and distinctness properties give cuspidal chains,
and the rank-zero hypothesis gives sign one. This is terminal.

The weighted identities, their positivity and rank hypotheses, and the
compatibility of bases and lengths with block identity and parity remain
inputs to this deduction.
