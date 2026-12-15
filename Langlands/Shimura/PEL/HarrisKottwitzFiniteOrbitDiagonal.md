# Transport of the finite rational diagonal

The orbital test on a pair of conjugators puts the away component first.
`finiteOrbitEquiv` applies the finite adelic splitting `localSplit`, switches
the two factors, applies the given centralizer isomorphisms, and identifies
the result with the product subgroup. `finiteOrbitDiagonal` is the image
of the rational diagonal in the ambient group of pairs.

The compatibility of the original quotient with counting implies discreteness
by the finite diagonal lemma of `HarrisKottwitzRegularSliceCovolume`.
Both the equivalence and the inclusion of the product subgroup preserve
this property. Restricting the image to the product subgroup recovers
the image under the equivalence alone.

`finiteOrbitEquiv_map` uses the two factor measure identities from the
normalization of `RegularTripleOrbitalData`. The product pushforward and
swap identities turn the split measure into `productSubgroupMeasure`.
Then `finiteOrbitDiagonal_quotient` applies `isCompatible_map_count`.
The resulting quotient measure has precisely the prescribed total mass
because the preimage of the whole quotient is the whole original quotient.
These are measure transport consequences of the definitions, independent
of the geometric interpretation of the orbits.
