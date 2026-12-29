# Flat transport of the principal graph lift

Suppose the second coordinate of a principal graph is induced on the smaller Levi from an irreducible unitary coefficient. `PrincipalGraph.picture` gives a `Wall.FiniteLift` to the refined parabolic for each outer exponent. Its values on compact-finite sections satisfy `PrincipalGraph.Relates` by `picture_relates`.

The construction uses existence of compact-finite lifts from `ArchimedeanWallGraphLift`. The lift is unique by the graph property, and it is linear there by linearity of the graph and of the section map for induction in stages. Lean extends this map algebraically to the entire smooth section space. The values of this extension outside the compact-finite subspace play no role in the asserted properties.

`Relates.flat` shows that simultaneous flat transport preserves the relation. It suffices to check on the maximal compact. At a compact point the two level sections coincide on the smaller maximal compact because both arguments multiply to a compact element in the ambient group. Compact restriction determines the level section, and hence its vector in the smaller principal series. Since flat transport preserves compact finiteness by equivariance, uniqueness now gives `picture_flat` on compact-finite inputs.
