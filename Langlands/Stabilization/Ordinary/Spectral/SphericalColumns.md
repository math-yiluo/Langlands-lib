# Spherical pairs in the assembled discrete coefficients

Arthur, *A stable trace formula I*, §7, pp. 99–100, (7.9)–(7.10),
compares adelic discrete coefficients. In §8, pp. 112–113,
(8.12)–(8.15), the coefficient at a level is obtained by summing
over outside labels. This module derives the effect of the first
comparison on the second sum using the character coordinates of
`CoefficientTransfer` and the ordinary `DiscreteComponent.LocalLabels`.

## Collecting the infinitesimal characters

At a fixed site and radius, `Coordinates` is the disjoint union of
the extended representation indices over the infinitesimal character
parameters. `locate` places an ordinary support class in the summand
of its infinitesimal parameter and then applies the representation
embedding for that parameter. Keeping the parameter in the index
makes this an injection.

`discrete` evaluates the assembled transfer coefficient in that
summand. `Cancelled` is the equality with the ordinary coefficient
extended by zero in each summand. `Covers.cancelled` obtains it from
the cover, compatibility, nonnegative radius and difference hypotheses
of `CoefficientElimination`. Under this comparison the assembled
coefficient equals the tagged `aDisc` on the image of `locate` and
vanishes on its complement.

## The local and outside pair

`SphericalPairs` embeds the spherical support of one component into
the site support preserving `aDisc`. It specifies a set of global
coordinates for each pair of enlarged labels. Its intersection with
the ordinary image must be exactly the spherical classes at that
pair, using the given embeddings of local and outside labels. Extra
coordinates are allowed.

The sum over each set has at most one nonzero term. Indeed, cancellation
excludes every extra coordinate, and `LocalLabels.separates` determines
a spherical class from its two ordinary labels. Thus the pair
coefficient equals `aDisc` on the original pairs and vanishes both
for extra outside labels above an ordinary local class and for every
label above a missing local class. Reindexing the outside sum by the
spherical fibre gives `LocalLabels.weighted` with constant ratio one.
The last identity uses `tsum` and supplies no estimate for the whole
outside series. Realizing the coordinate sets and proving the discrete
comparison hypotheses are separate requirements.
