# Vertex maps for exchanges of whiskered unit cones

`ComputesExchange` expresses compatibility between a square of
additive functors and a square on their derived categories. The
vertical functors have levelwise isomorphisms after localization.
The horizontal functors have computation maps from the localizations
of their degreewise values to their derived values. The compatibility
equation compares the two paths from the localized complex under the
first horizontal and last vertical functors to its derived value
under the first vertical and last horizontal functors.

`computesExchange_of_fstRealization` obtains the equation for
horizontal functors computed levelwise from `FstRealization`.
`computesExchange_paste` uses naturality of the computation maps and
the derived square to prove the same equation for consecutive
horizontal functors. `nearbyUnitOnComplexes_eq_paste` identifies the
computation map for `Lj ⋙ R(r) ⋙ Li` with this pasting.

`unitConeExchangeWithUnit_hom₁` and `unitConeExchangeWithUnit_hom₂`
identify the two vertices of the exchange of whiskered unit cones
with supplied squares satisfying the computation equations. The
source categories of the two units are Grothendieck abelian. For the
second-vertex formula, both `j` and `j'` preserve K-injective complexes,
and their targets admit K-injective resolutions. The proof checks the
derived comparison on a K-injective representative, using the
projections of the cone computation maps and cancelling the
isomorphisms at the initial and final vertices.
