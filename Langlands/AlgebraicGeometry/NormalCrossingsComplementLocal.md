# Local criteria for strict normal crossings complements

The module gives two consequences of `IsStrictNormalCrossingsComplement`. Both use its definition by local étale coordinates and basic opens.

- `IsStrictNormalCrossingsComplement.of_closedPoints` applies on a Jacobson scheme. Take the union of the opens admitting the required coordinates. Its closed complement would contain a closed point of the scheme if it were nonempty. The assumed chart at that point puts the point in the union, so the charts cover the scheme.
- `IsStrictNormalCrossingsComplement.of_openCover` applies to an open immersion when the inclusion of its inverse-image open on each member of an open cover has the local charts. For a cover map `p` and a chart on `W`, the open image of `W` in the ambient scheme is isomorphic to `W` via `p.isoImage W`. Pulling the coordinate functions back along the inverse isomorphism preserves étaleness. The preimage of a basic open is the basic open of the pulled-back section, and pullback of sections preserves the coordinate product. The image chart therefore gives the required equation on the ambient scheme.
