# Twisted rational representatives

An empty stable norm fibre has an empty list of representatives. Otherwise choose a rational point in it. All the other points are geometrically twisted conjugate to it by `exists_geometricTwistedConj_of_similitudeStableNorm`. The Galois-equivariant comparison of geometric centralizers in `SimilitudeGeometricCentralizers` carries the split torus coordinates of the regular target to the twisted centralizer of the chosen point. Here the comparison is used only as a group isomorphism, so a discrete coefficient topology suffices.

The finite orbit result of `SimilitudeSplitDescent` then applies. The specialization `nonempty_similitudeTwistedRepresentativesAt` takes the test field to be the finite completion and uses the torus in the definition of regularity there.
