# Choice of rational representatives for principal matching

The two finite lists of a `PrincipalCuts.Row` represent rational classes
on the twisted and the ordinary group. `Row.Separated` requires each list
to have no repetition up to its rational conjugacy relation. `Replete`
requires this separation and simultaneous freedom to replace every point
by the conjugate under an independently chosen group element. The change
of row must respect factors and measures in the sense of `Row.Change`
with the identity charts of `SwapPrincipal`.

`RepresentativeClosure` generates `saturation` by adjoining every separated
row reachable in finitely many such changes of representatives. This is
a construction from `Row.Change.matches`. Induct on the changes, using the
identity map on both Haar measures and tests. The resulting
`matches_saturation` proves equivalence of the systems of equations,
so `PresentsRows.saturation` gives the same principal matching predicate.
The equivalence itself requires no separation hypothesis on the initial
rows and makes no assertion of existence of particular representatives.
