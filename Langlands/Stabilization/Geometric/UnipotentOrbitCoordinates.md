# Parametrizing product occurrences and endoscopic flags

The two enumerations in J. Arthur, *A stable trace formula I. General
expansions*, §10, Lemma 10.2, pp. 139–140, motivate a common set of
coordinates. The use of partial inverses here is an internal construction
for the finite sums of `UnipotentFlags`. Terms omitted in the
rearrangement are still present in those sums.

`LeviOrbitFamily` separates a class $b$ of Levi data from the orbits $g$
of extensions above it. All the pairs $(b,g)$ share the same ambient Weyl
action at $b$. The inner and ambient relative Weyl groups are identified
by an isomorphism. Fix a set $J_b$ of transported labels with one chosen
label. The two lists of coordinates are

* a product over $b$, with a label in $J_b$, a point of the inner Levi
  orbit and a point of the ambient relative orbit of the datum
* a flag over $(b,g)$, with a label in $J_b$, a point of the outer orbit
  and a point of the Levi orbit in the overgroup.

Given injections of the dependent sums of these lists into the two
occurrence types, `orbits` constructs `FlagOrbits`. The marked points
and chosen labels give its representatives. The extension weight is the
size of the extension orbit times the individual centre ratio.
`LeviPairOrbit.scalars` forms all three rational coefficients directly
from the orders and kernel ratio and verifies their complex casts.

For an injection $e$ of a dependent sum, `FlagOrbits.index` applies a
partial inverse followed by the first projection. It gives `none` exactly
off the range. Over a given first coordinate, evaluation of $e$ on the
second coordinate is a bijection onto the fibre. Injectivity follows by
cancelling $e$, and an inverse image exists by the partial inverse law.

`LeviOrbitFamily.counts` applies these bijections to the actual product
and flag types and takes cardinalities of the products. This gives the
two multiplicities in `FibreCounts`, both with factor $|J_b|$. The
pointwise Weyl orders and individual group and Levi weight identities
in `Weights` pass to the fibres by the same description of the range.
The construction assumes the actions, injections and pointwise identities.
It does not prove vanishing outside the ranges, or the comparison of the
stable labels and integrals inside them.
