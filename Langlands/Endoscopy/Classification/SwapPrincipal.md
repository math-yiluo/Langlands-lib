# Principal matching under the parameter swap

The proof of (ECR1) in Theorem 5.4.1 of Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
*Local intertwining relations and co-tempered A-packets*, §5.4, compares
the input and output twisted characters on matching tests. This module
isolates the change of test coordinates in that argument. The geometric
matching equations are those of `PrincipalCuts.Row`.

An `Orbit.Corresponds` comparison preserves the discriminant and identifies
the rational classes with their centralizer volume calibrations. It permits
conjugation of the representative. `Row.Change` uses two bijections, one
for the stable orbits of the connected group and one for the twisted
orbits. The twisted bijection preserves the transfer factors. Under the
ambient measure comparisons, `Row.Change.matches` reindexes each of the two
finite sums and uses `SameOrbit.integral` on every term. This includes a
row with empty twisted side.

`Transfers.PresentsRows` expresses principal matching as the conjunction of
the equations on the chosen rows. For the parameter swap, the GL coordinate
map comes from the two charts of the cut complex. The connected group is
identified by equality in the packet catalog. `connectedMap_haar` and
`connectedMap_test` check the restricted measure and the restriction of the
cast test by equality induction.

`GLComparison.CoversRows` asks that every equation needed at the original
key can be obtained from an equation at the swapped key. Using the two
presentations, `matching_of_rows` therefore transports matching to the
original key. With an ambient compact volume calibration on the GL side
and second countability there, `principalKeys_of_rows` also identifies the
input trace via `GLComparison.principalKeys`. This does not establish the
orbital presentations, the geometric correspondence of rows or the
commutation of Aubert duality with transfer.
