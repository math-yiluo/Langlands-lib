# Descent data determined by a chart

The common root data and normalizer comparisons in Waldspurger,
*Changement de caractéristique et intégrales orbitales pondérées*,
§§1.1–1.5, motivate keeping the action on characters and the leading
terms of the root multipliers. For the filtration and grades of
*Endoscopie et changement de caractéristique*, §§2.1–2.3, the values
of those multipliers give the affine displacements. The following
uniqueness and grid results are consequences of this description in
the coordinates of `FacetChart`.

## Uniqueness for a fixed chart

`Chart.Realizes.unique` proves that two transports realized by the same
chart coincide. Given a tame operator, choose an absolute Galois element
realizing it. Every geometric torus point comes from a torus point under
this element, by applying the realization property to the inverse.
The embedding is injective. The two proposed images of each character
therefore have identical values on all geometric points, hence agree
by `WeightImage.character_ext`. The permutation of roots is then fixed
by the injectivity of the root map.

For each root, evaluate both transformation laws on the geometric root
vector and project to the common target root coordinate. The two tame
scalars agree. Their reductions are units, so the kernel formula for
graded reduction shows that each proposed shift is the exact valuation
of the scalar. With the degrees identified the reductions also agree.
This proves uniqueness of all four parts of the transport.

## Aligned expansions

`PinnedData.Matched.transport` takes two aligned expansions in common
words under the prime and rank bounds. It chooses the transport supplied
by `pinnedTransport`. The lemmas `left` and `right` give its two
realizations. By uniqueness, `realizes_iff` lets one reuse *any* transport
realized by one expansion on the other one.

`PinnedData.Matched.exists_common_grid` starts with the matched pinned
data alone under those bounds. It uses `pinnedExpansion`, identifies both
weight actions by `pinnedWeight`, and applies `Chart.Realizes.common_grid`
to the rational coordinates from the two realizations. The resulting
positive grid denominator is prime to the residue characteristic.
Uniqueness is asserted for the chosen charts. The theorem does not
identify charts with different choices of words.

When a common tame model is given, `TameCommonFacets.compareQuotient_eq`
identifies its comparison with `Chart.Realizes.compare` by definition.
Both maps go through the same leading coefficient quotient at every
fixed position and rational depth.
