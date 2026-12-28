# Finite local rows for a regular stable sum

For the stable products in Arthur, *A stable trace formula III*, §3,
pp. 39–41, the rows in `LeviFullRows` must sum actual ordinary classes
with appropriate measure factors. This module constructs such rows for
the projections of each regular stable class $\delta$ and specifies when
their tensor computes the regular stable orbital integral.

At $i$ let $P_i$ be the distinct local orbits in the projection of
$\delta$. For each $b\in P_i$, `FactorChoice` gives a measured index
$q_i(b)$. The index determines the local orbit, since two projections
meeting at a point coincide. Given nonzero local ratios $r_i(b)$,
`regularRows` gives weight $r_i(b)^{-1}$ to $q_i(b)$. Injectivity
identifies the support and each coefficient exactly. `regularRows_stable`
proves geometric conjugacy modulo the local central torus on each row
using lifts in the original stable class.

The tensor row with the same label $\delta$ at each place uses all
tuples in $\prod_i P_i$ exactly once. It has support in the height
domain precisely when every combination is admissible
(`regularRows_domain`). `RegularOrbitLevels` gives a component criterion
for this hypothesis.

Suppose every combination is admissible and the ratio of the assembled
product measure to the ordinary basis element at $p$ is
$a\prod_i r_i(p_i)$, with $a$ independent of $p$. Then the tensor row
equals $a$ times `FactorChoice.stableSum` on the restricted orbital
class. The proof reindexes the finite sums, uses equality of the
restricted and full orbital integrals, and cancels $a$ in each term.
Under `RegularNormalization`, `regularRows_stableSum` identifies this
value with $a$ times the basis-normalized regular stable sum for every
full test whose restriction belongs to the test space of the basis.
The measure factorization is a hypothesis of this last comparison.
