# Finite sets in a common affine open of projective space

`exists_affineOpen_projectiveSpace` gives one affine standard open containing
any finite set of points of projective space over a commutative ring.
`IsHProjective.exists_affineOpen_finset` pulls that open back along a closed
immersion into projective space over an affine base.

The proof avoids the inclusion-maximal homogeneous primes in the finite set.
These primes are pairwise incomparable. A homogeneous component separates
each ordered pair of distinct maximal primes because their ideals are
homogeneous. For a new prime, multiply the separating components and a
coordinate outside that prime. This gives a positive-degree homogeneous
element lying in all the preceding primes and outside the new one. If the
previous element belongs to the new prime, raise the two elements to powers
of equal degree and add them. The sum lies outside all the selected primes.
The standard open of this element is affine by `Proj.isAffineOpen_basicOpen`.

`HasFiberwiseAffineNeighborhoods` expresses the corresponding property for
finite sets in individual fibers of a morphism. The theorem
`hasFiberwiseAffineNeighborhoods_of_locally_hProjective` chooses an affine
open of the base containing the fiber point and lifts the finite set to
that restriction. It applies the projective result there. The image of the
resulting affine open under the open immersion into the original source
is again affine.
