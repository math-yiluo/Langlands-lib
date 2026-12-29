# Matching near a rationally matched strong row

For local matching data $A$ over a nonarchimedean local field of characteristic
zero, `A.matchedRows` consists of the strong auxiliary rows $d$ for which the
projection of $d$ is related to some rational regular source point. The topology
is the subspace topology on the strong rows. The condition concerns existence
of an orbit, independently of the value of any orbital integral.

`isOpen_matchedRows` proves that this subset is open. For $d$ in it,
`near_matched_row` proves local constancy at $d$ of the measured matching sum
for any fixed source test under `A.SliceVariation`. Under this same hypothesis,
`matches_near` supplies a single auxiliary test whose stable orbital integral
agrees with the sum at every strong row in some neighborhood of $d$.

## Proof

`near_of_slice` applies the regular slice theorem upstairs. A sufficiently
nearby row is conjugate to a point of a prescribed neighborhood in the slice.
Geometric conjugacy projects downstairs, so the slice point has strong norm
and hence is regular upstairs. This permits testing a conjugation invariant
property on strong rows in the slice.

At a match, `normLift` supplies a local inverse to the map of neutral
centralizers. Its section gives a rational match on the nearby slice, and
`Factors.locus_eq` transports existence by geometric conjugacy. This proves
openness without factor variation. For the matching sum, `NormLift.near_row`
gives the assertion on the slice and `matchingCovariance` with central
element one transports it. Finally `finite_matches` interpolates the value
at the single central row. By `stableLocal` that same test realizes the
constant value throughout a possibly smaller neighborhood.

## Origin and scope

This is a local consequence of the matching equation in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, I.2.4, pp. 34–35, towards
the simultaneous transfer problem in I.4.11(i), pp. 95–96. The proof uses
`MatchedSlice` for compact families and the existing stable interpolation
and local constancy theorems. It leaves relative factor variation as a
hypothesis and gives no assertion about neighborhoods of unmatched rows,
singular limits, or gluing over different data.
