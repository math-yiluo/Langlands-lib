# The norm-one domain inside the Harris similitude domain

The module compares the norm-one domain `HarrisUnitaryDomain` with the domain
`HarrisRealGroup ⧸ harrisKInfinity` of the real similitude group through
`harrisUnitaryDomainInclusion`.

`harrisUnitaryDomainInclusion_injective` holds because the norm-one stabilizer is the
inverse image of the real stabilizer under the unitary inclusion.

`isOpenMap_harrisUnitaryDomainInclusion` and
`isOpenEmbedding_harrisUnitaryDomainInclusion` assume `0 < n`. On the open locus of
positive multiplier, the proof divides an element by the central scalar whose value is
the positive square root of its multiplier. The result has multiplier one and depends
continuously on the element in the subgroup topologies on the units. The scalar lies in
the real stabilizer, so the normalized element represents the original class.
Conversely, every representative of a class in the norm-one image has positive
multiplier, because the multiplier is positive on the real stabilizer
(`harrisKInfinity_multiplier_pos`). The preimage in the real similitude group of the
image of an open set of the norm-one domain is therefore the image of an open set of
the positive locus. The quotient topology then shows that the image is open.

`harris_multiplier_pos_of_smul_slice` uses the same positivity on the stabilizer. If a
similitude `a` carries one point of a translated norm-one domain `t • X₁` to another,
then `a` has positive real multiplier.

These are consequences of the central-scalar and stabilizer descriptions of the
Harris domain in Harris and Taylor, *The Geometry and Cohomology of Some Simple Shimura
Varieties* (2001), §III.1, printed p. 92. The scalar normalization uses the
group-level construction `harrisSplitCentralScalar` and `harrisAbsMultiplierRoot` of
the module `HarrisUnitaryCentralSplitting`.
