# A finite realization of the generic toral lift

For a diagonal model, fix compatible function fields $F$ of the quotient
and $E$ of the cover in the chart at `true`. A `FiniteLift` of a tuple of
sections consists of a finite Galois extension $T/F$ containing $E$,
compatible constant and chart maps, and a `GenericLift` over $T$. It also
requires that an automorphism over $F$ fixing $E$ and acting trivially on
the lattice be the identity.

`GenericLift.finiteLift` starts with a lift over a Galois extension $L/F$
with compatible towers and assumes the ambient Weyl order is a unit in the
constant field. Use the joint splitting field of `DiagonalSplittingField`
for $T$. Its embedding of $E$ agrees with the given embedding into $L$.
Compose the cover chart map with this embedding and the constant map with
the inclusion of $F$ into $T$. Their compatibility follows by mapping to
$L$, where the original towers commute. The vector and factored action
from `DiagonalSplittingField` now satisfy the hypotheses of `descend` in
`DiagonalLiftDescent`.

For faithfulness, lift an automorphism of $T/F$ to $L/F$. Triviality on the
lattice places the lift in the lattice kernel, and fixing $E$ places it in
the deck kernel by `mem_ker_deckProj`. The intersection fixes $T$, so the
original automorphism is trivial.

Finally, for any choice of `FunctionFields`, a jet and a tuple satisfying
its `Sections` conditions, `finiteLift_nonempty` applies this construction
to the lift over the separable closure given by `lift_over_functionFields`
in `DiagonalFields`, under the same Weyl unit hypothesis.
