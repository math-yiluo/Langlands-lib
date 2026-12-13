# Weyl inversions in matrix coordinates

This module derives the order criterion for `RootData.inversions` and the
invariance of `RootData.kind` for matrix root data as in `SimilitudePrincipalSeries`.
The argument works with arbitrary valuation coordinates on the torus.

`weylEntry` applies the component permutation to the row and column of a
matrix entry. The lattice order identity from `PrincipalSeriesTorusCoordinates`
shows that the new weight is the old weight composed with the inverse Weyl
action. On the height cocharacter of `SimilitudeRootSigns`, the sign of a
weight is determined by the order of its endpoints. This cocharacter is
strictly positive on all indexed roots. Hence `mem_inversions_iff` detects
an inversion by reversal of the endpoint order. Since the mirror has equal
weight, reversing just one indexed entry and its mirror among the positive
nonmiddle entries gives a singleton inversion set.

Suppose the Weyl group preserves each coordinate block (`PreservesBlocks`).
The permutation commutes with the antidiagonal involution, so it preserves
the condition that the two endpoints are conjugates. If a positive weight
stays positive, any positive entry of half that weight also stays positive,
as seen by evaluating the doubled identity on the height cocharacter. The
block condition keeps that half-entry in the Levi. Applying this argument in
both directions shows that the rank-one kind computed in `PrincipalSeriesEntryDegrees`
is unchanged, since the component itself is unchanged. The identification
in `PrincipalSeriesRootIdentification` transfers the equality to arbitrary
matrix root data. In particular `exists_mapsRoot` gives a positive preimage
of the same kind whenever the inverse permutation preserves the order of
the endpoints.
