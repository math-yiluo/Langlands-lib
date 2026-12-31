# Proper parameter schemes for simultaneous local bounds

The product in Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, pp. 84–85, runs over the finitely many points off the regular
semisimple locus. This module assembles separate local bounds into the
simultaneous bound used for the diagonal action in `LoopRepresentatives`.

`ProperTuple` records a proper parameter scheme with projections and the
existence of a simultaneous lift for each family of maps from a test scheme.
For finitely many proper schemes `properTuple` obtains this by induction.
Start with the base, then form a fibre product at every insertion. The
projections compose with the old projections, and the new lift is the pair
of the old lift and the new coordinate. Only existence of lifts is used.

`LocalBound.pi` uses the tuple of the given proper schemes. The truncation
is the product of the local truncations. The translations taking a point into
it can be chosen separately, and the simultaneous lift for maps from the
field realizes a tuple of points after a bounded translation.

`actionAt` is the action in the loop coordinates at one marked disc.
`LoopBounds.ofLocal` uses local bounds for the projections of the set of
adjusting translations. The global hypothesis is a proper parameter scheme
with a point map to Picard torsors meeting every class modulo gluing an
allowed tuple of translations. The allowed tuples themselves need not form
a product. Only their coordinate projections enter the local estimates.
The empty set of marks is included.
