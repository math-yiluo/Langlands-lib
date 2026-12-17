# Comparing group points by Frobenius descent

`Langlands.Ngo.Counting.completedPoints` proves `CompletedPointsStatement` for the local comparison in Ngô, *Le lemme fondamental pour les algèbres de Lie*, Lemma 8.2.4 and Proposition 8.2.5, printed pp. 143–145.

Each point of the affine group over a separable closure has locally constant Galois orbit map. Indeed the corresponding algebra map has a finite fixing field, so its stabilizer contains an open subgroup. Hence `localFrobenius` supplies a geometric Frobenius lift and, for every such lift, the automorphism of the inertia invariants. Each inertia invariant is periodic, and those fixed by the lift are precisely the absolute Galois invariants.

The embedding of the maximal unramified extension into its completion intertwines Frobenius by `completedFixed`. That theorem also descends fixed scalars to the base field. Consequently `periodicPoints` yields an injective equivariant map on group points and a preimage for every point of positive period. Equivariance transfers periodicity in the other direction.

For a fixed point, take a preimage using period one. Injectivity and equivariance force this preimage to be fixed. This proves surjectivity on fixed subgroups, giving the claimed isomorphism. Finally the common unramified point of a base field point must itself be the scalar extension of that point by injectivity into the separable closure. Functoriality of scalar extension then gives compatibility with extension to the completion.
