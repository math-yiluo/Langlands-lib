# The coefficients detected by group products

The regular group rows in `RealProductTorusMatching` use the real elliptic
transfer of $\mathrm{SL}_2$. This transfer is invariant under inversion on
each norm-one torus. As a result, two rational rows may be indistinguishable
on the group side. The map `traceRow` keeps the full finite local row and
the real coordinate at each selected real place. The latter is half the
matrix trace. `groupRows_factorsThrough` follows from
`testTransfer_eq_of_re_eq`. The pushforward `b.mapDomain (traceRow r)`
thus adds exactly the coefficients that are evaluated together.

Suppose the finite sampling region $W$ is open, at least one real place
is selected, all the selected radicands are nonsquares, and the real
group and torus measures are Haar. Take any finite list of distinct
central tuples and Jordan measures $A$ for every tuple, coordinate and
sign. `sourceExpansion_eq_iff` proves that two source expressions agree
on all pure products if and only if

* their regular coefficient vectors have equal pushforward by `traceRow`,
* their measured singular coefficients $p$ are equal at every central
  tuple, sign pattern and finite local row.

If at least one finite place is selected, `traceRow_injective` uses the
field embedding into that completion in both quadratic coordinates.
Then `sourceExpansion_injective` recovers the original regular vector.
The pushforward formulation also applies with no selected finite places.

## Separation argument

On a finite set of regular rows, `isolate_traceRow` combines
`finiteTest_separates` with one `exists_halfTrace_separator` at each real
place. The resulting product is one on the chosen fibre, vanishes on the
other fibres in the set and kills each individual Jordan term. Applying
this to the union of the two regular supports recovers each pushforward
coefficient. Conversely, `groupRows_sum_eq` factors the row function
through the trace map and applies `Finsupp.linearCombination_mapDomain`.
After cancelling the regular parts, `orbitalSum_injective` separates the
real signed orbits and `finiteDistribution_injective` separates their
finite masses.

## Testing independent expansions

`sourceExpansion_eq_transferred_iff` allows unrelated regular vectors
$b,b'$ on the two sides. For a common projection $\pi$ of the target
indices and arbitrary finite masses $c$ on them, testing the explicit
transfer is equivalent to equality of the two regular pushforwards and
`CalibratedOrbits` for $p,c$. Indeed `existsUnique_calibratedOrbits` and
`sourceExpansion_eq_transferred` convert the target to a source
expression and the separation result applies.

With nonsquare global radicand, `matching_expansions_iff` gives the same
criterion for all pairs of finite combinations with `RegularAgreement`.
The forward implication uses a single group product and its transfer.
For the converse `torusExpansion_of_regularAgreement` compares the
independent torus combination to the pushforward of the group combination.
These equivalences test the product formulas themselves. A global
application still needs decompositions of the actual orbital integrals.
