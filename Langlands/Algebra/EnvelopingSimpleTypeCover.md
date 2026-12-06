# Simple types in a Noetherian enveloping module

The enveloping module of an irreducible complex Lie representation is simple, since every enveloping submodule is a Lie-stable complex subspace. A linear Lie intertwiner is also linear for the enveloping actions, by induction on the enveloping algebra.

An embedded irreducible Lie representation has a simple image, with an associated isotypic component. In a Noetherian module there are only finitely many nonzero isotypic components because they form an independent family. Two simple images in the same component are isomorphic for the enveloping actions, and the isomorphism restricts to a Lie intertwiner. Choosing an embedded representative in each occupied component gives `SimpleLieEmbedding.exists_finite_cover`, with the representative carriers in the prescribed universe.
