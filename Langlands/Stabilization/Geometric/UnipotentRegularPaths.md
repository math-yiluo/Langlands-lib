# Matching the regular sums of two original tests

This calculation concerns the stable sums at the original places in
the comparison of Arthur, *A stable trace formula I*, §1, pp. 17–19,
and §10, pp. 139–140. It derives `RegularOrbit.Factors.Match` from local
transfer equations, changes of ordinary orbital integrals and the
normalization of the product of transfer factors.

`RowChange` compares one matching row with a fixed ambient row. It
combines a map of matching orbits with source and target multipliers
and a pointwise identity of normalized factors up to a unit. The identity
map with all multipliers one is `RowChange.refl`.

`FinitePath` uses a pair of locally matching tests. It requires descent
of the ordinary orbital integral to the ambient source test on matching
points and a reindexing of the array by the rational target transversal
with the indicated change of orbital integral. `JointPath` makes the
corresponding requirements on one matched pair at infinity. Its source
and target multipliers are products over the infinite places. The
target half-discriminants convert classical to normalized integrals.

For each path, the sum theorem first reindexes the target array and
applies the matching equation. It then uses `OrbitMap.alignment` and
the mass formula, replacing each lifted orbital integral by its value
on the chosen ambient representative. Thus the sum is the normalization
unit times a common ambient expression. At infinity the latter involves
a single joint orbital integral on each tuple.

`Factors.Paths` pairs such paths with the same ambient test and row in
each block. `match_of_product` takes the quotients of the normalization
units. Equality of their total products gives product one for the
quotients. The proof divides only by units, so vanishing sums and empty
finite place sets are allowed. The path data and the product equality
are hypotheses. In particular this lemma does not extend the strongly
regular matching equations to singular rows.
