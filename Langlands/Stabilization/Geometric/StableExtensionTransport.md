# Stable transport by conjugations of extension marks

Arthur's *On the transfer of distributions. Weighted orbital integrals*,
proof of Lemma 9.2 around (9.14), pp. 91–94, groups extensions under the
conjugations preserving the Levi datum. In the stable recursion of
*A stable trace formula I*, §8, (8.1)–(8.2), pp. 104–106, a change of
representative must respect the ordinary term and the proper extensions.
This module derives a criterion for making the comparison on a generating
set of conjugations. It uses the recursion in `OnePlaceExtensionClasses`
and the matrix actions in `GlobalExtensionOrbits`.

## Comparing the recursions

A `Matching` preserves the joint quasi-split and unramified condition.
At two active entries it identifies the ordinary transferred values and
pairs the proper branches by an equivalence that preserves their
coefficients and relates their successors. `Matching.largest` relates
two entries if some matching relates them. The same matching witnesses
the comparison of each successor, so this union still satisfies the
recursive condition. In particular `Matching.stable` applies to it.

The union is an equivalence relation. Equality supplies the diagonal.
`reverse` uses the inverse bijection of branches. For `compose` the
intermediate entry is active whenever the first is active. Compose the
two bijections there and use each intermediate successor as the witness
for the next step. `transport` now propagates the relation along a group
action by induction on subgroup closure. For an inverse move apply the
forward comparison at the inverse translate and use symmetry.

## Application to extension marks

For a fixed label, `Actions.GeneratorTests` asks for a set of elements
of the stabilizer of the Levi mark whose images generate the action
group at each representative. Whenever such a conjugation takes one
enumerated mark to another, their entries must admit a matching. This
is a hypothesis on ordinary transfers and the recursive data. The
matching may depend on the pair of entries.

`match_move` uses the equivariance of the position map to apply these
tests to the projected generators. `transport` gives the result for the
whole group. If two extensions have the same class, `Actions.orbit`
puts both in the orbit of the marked point for that class. `match_class`
compares them through this point. The extension enumeration, the finite
actions and the comparisons for the chosen generators remain inputs.
