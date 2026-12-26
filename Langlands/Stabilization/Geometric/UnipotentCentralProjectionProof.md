# Projecting the unipotent coefficients

`unipotentCentralProjection` proves `UnipotentCentralProjectionStatement`
of the module `Langlands.Stabilization.Geometric.UnipotentCentralProjection`.
It compares the two finite sums at a fixed unipotent label in the ordinary
trace formula. The normalizations come from J. Arthur, *A stable trace
formula I. General expansions*, §1, (1.4), and §2, (2.4) and (2.6). The
proof uses the individual integral and raw coefficient comparisons in
`InvariantRow.FromUnipotent`.

## Simultaneous classes

By `rationalUnipotentOrbit` the semisimple part $s$ of each representative
with a unipotent label is the image of a rational central unit $z$ lying
in the central units of the outside levels. By `embedAt_rationalAt` the
localization of $s$ at a place $v$ of $S$ is the image of the localized
unit under the local central inclusion. The centralizer functor of a
central point is the full group. The group is connected reductive, so its
identity map and the neutral centralizer inclusion both represent this
functor (`ConnectedCentralizer.neutral_represents` and
`ConnectedCentralizer.reductive`). The resulting isomorphism gives
surjectivity of the neutral centralizer on local points. Thus every local
conjugator is allowed (`RationalPair.InNeutral`).

`centralUnitWeight` makes the rational component group trivial. The
identity stabilizes the pair, so its component stabilizer has order
one. A unit stabilizing the simultaneous class must stabilize the
semisimple class, whose unit stabilizer is trivial by `unipotentClass`.
Again the identity belongs to the stabilizer, so the central unit
stabilizer has order one.

A simultaneous equivalence yields conjugacy of the local unipotent
factors $s^{-1}x$ by composing the localized rational conjugator with the
neutral one. Conversely, equality of the tagged conjugacy classes
identifies the components and gives a local conjugator, which is allowed
by the previous paragraph. Take the rational conjugator to be the identity
and the central multiplier to be $wz^{-1}$, where $z$ and $w$ are the
central units of the two representatives. This proves the class
comparison. By `unipotentClass` equality of orbital labels gives the same
criterion. Uniqueness in `InvariantExpansion` therefore makes the index
type over one label a subsingleton. Its nonemptiness is equivalent to the
existence of a representative of the label meeting the outside levels, by
the outside condition on each row and the covering property.

## Comparing the masses

For a matching pair $y,b$ let $z$ be the integral scale. The common
orbital label and $I_y=zI_b$ give an orbital ratio $z r_b$ for the
measure of $y$. By `DistributionBasis.OrbitalRatio.unique` this is
the recorded ratio $r_y$. The weight in (2.4) is one by `unipotentClass`.
With both stabilizer orders equal to one, the projected mass is
$$
  (a_b/z)\,r_y=(a_b/z)\,(z r_b)=a_b r_b .
$$

Use `DistributionBasis.UnipotentLifts.projectsAt_iff` to restrict the raw expansion to the
chosen label, and the hypothesis `Y.Projects C` to write the elliptic
coefficient as the sum of the masses of the rows of `Y`. If a nonzero
coefficient occurs in the fibre, the outside condition and covering give
a matching simultaneous row, which is the only row. All other raw terms
in the fibre vanish by distinctness on the nonzero support. Each sum
therefore reduces to the single mass just computed. Otherwise the raw sum
is zero. An ambient row with zero raw coefficient has zero mass directly.
Any other ambient row has a match by hypothesis, necessarily in this
fibre, so the mass identity gives zero again. This also treats empty
index types.
