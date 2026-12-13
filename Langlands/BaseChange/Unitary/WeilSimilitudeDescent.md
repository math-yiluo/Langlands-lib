# Closed factors for Weil restrictions of block similitude groups

For the product of coefficient rings with partner involution in `WeilSimilitudeDiagram`, assume that the trace is scalar and that conjugation differs from the identity on the chosen coordinate. Use the same hypotheses on injectivity, étaleness and splitting as `PartnerProjection.weilFactors`. In particular the splitting domain splits both the multiplier algebra and the chosen coefficient ring over the base.

`closedWeilFactors` equips those factors with closed inclusions. For each multiplier embedding, the two inclusions are obtained by base change from `AdjointPattern.diagonal_composite_closed` and `AdjointPattern.inclusion_closed`. This also allows the use of `ClosedFactors.product` for a collection of Weil restrictions.

`weilBorelPair` assumes that the splitting domain is finite étale over the base. Injectivity and integrality make the map of spectra surjective by lying over. The set of embeddings is finite by `finite_maps_to_domain`, so after indexing by a finite ordinal we apply `ClosedFactors.descend`. This proves reductivity of the ambient group, closedness of both inclusions, the relative torus and fibrewise maximality properties, and the relative Borel property.
