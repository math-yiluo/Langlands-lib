# Pinning coefficients and the normalizer word parameter

The normalization comparison of Mœglin–Waldspurger I.6.3 (13) motivates
the reflection calculation developed here. This module derives the
`WordParameter` used in the point blocks from a fixed pinning vector and
specified matrix realizations of the two words.

`coefficients_of_fixed_sum` takes additive coordinates on independent
root lines indexed by a finite set $S$. The character permutation $\tau$
preserves $S$, and the given additive action takes the component at
$\tau j$ to that at $j$ with multiplier $\alpha_j(v)$. Reindexing the
invariant sum and subtracting the original sum gives, by independence,
$$\alpha_j(v)c_{\tau j}=c_j.$$
These are the equations `FixedCoefficients`.

`Realizes` identifies the root tuple, coroot product and twist permutation
of a reflection block with the absolute ones. The geometric and dual
blocks from `DiagramPointBlock` satisfy these identities by construction,
assuming the based twist, the action on both lattices, and the restriction
condition on the character permutation used there.

* In the ordinary case the parameter is $c$ itself. The diagonal-times-
  reflection formula for the rescaled rank-one lift gives the word identity.
* For paired summands the character of the highest root is the product
  of their two characters. `Realizes.pair` multiplies the component
  equations, allowing either ordering at the image pair. In characteristic
  zero `Realizes.folded` uses $c_1c_2/2$ on each pair. The constant divisor
  survives the permutation and the pinned symmetric-square formula gives
  precisely this highest-coroot factor times the longest lift.

`single_parameter` and `pair_parameter` specialize these results to the
highest lifts in the diagram. In the second case the twist must preserve
root sums and restrictions, the original twist must preserve `D.simple`,
and the two summands must add to the highest root in the datum being used.
The latter sum is `WallPairs.root` geometrically and `WallPairs.coroot`
on the dual side. `WallPairs.permutes` supplies the ordering alternatives.
The ambient and transported inner matrix lifts and the identification of
their diagonal tori are explicit hypotheses.
