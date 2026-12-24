# Joint characters on the visible discrete spectrum

`HeckeJoint.characters_of_commutative` supplies the `Characters`
hypothesis of `HeckePartition` at a fixed set \(S\) when the outside
level Hecke algebra commutes. The representation is the canonical right
action on the automorphic \(L^2\) space. The conclusion concerns every
irreducible closed subrepresentation with a nonzero outside fixed vector.

The proof extracts such a vector from `fixedIn`. The action preserves
norms and hence inner products. Its archimedean orbits are continuous by
restriction of `continuous_canonicalL2RightAction_orbit`. This gives the
infinitesimal character by `has_irreducibleInfinitesimalCharacter`.
The away group is closed, hence locally compact. The decomposition
`awayPoints_generates` and the same fixed vector give a character via
`exists_awayCharacter`. The level equality and
`hasSphericalCharacter_iff_away` translate its action to the spherical
condition in `IsSelectedByInvariants` on that very subrepresentation.

For `D : HeckeDiscrete X`, `D.adelicLevels` uses `AdelicLevels.ofOutside`
at \(X.V\). At any \(S\), injectivity of the subgroup inclusion identifies
the prescribed level with the reconstructed one. `D.exceptionalPlaces`
is \(X.V\) together with all places where the chosen local algebra fails
to commute. This set is finite by `OutsideAlgebra.exists_sphericalOff`
for connected reductive groups. `OutsideAlgebra.commutative` therefore
gives `D.characters` for every \(S\) containing `D.exceptionalPlaces`.
When the local algebras commute outside \(X.V\) itself,
`D.characters_of_spherical` gives the hypothesis at all original levels.
The argument does not deduce commutativity at an arbitrary prescribed
compact open level from reductivity alone.
