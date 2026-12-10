# Transport of the three centralizer factors at a rational lift

`SplitFiniteCentralizerNormalizationStatement` identifies the pushforward of
a split measure on the finite points of the centralizer algebra with the
product measure on the actual finite centralizer. The two factor measures
are pushed forward by the canonical centralizer point isomorphisms at \(p\)
and away from \(p\). The formula assumes an s-finite away measure.

The proof uses naturality of the centralizer inclusion under scalar
extension. At the two coefficient projections in `localSplit`, this
naturality identifies the finite centralizer point isomorphism with the
product of the two factor isomorphisms in split coordinates. The product
pushforward formula then gives the equality of measures.

`RegularGeometricCentralizerNormalizationStatement` computes the
pushforward from a reference adelic slice via an intertwining rational
centralizer transport. It assumes s-finiteness of both finite factor
measures. The image is the three-place product of the factor pushforwards
on the actual centralizers of the lift. The real factor uses the slice
with absolute multiplier one. The proof first transports the measure to
the lift's centralizer algebra using `sliceProductMeasure_map` and
`splitFiniteCentralizerMeasureTransport`. It then identifies it with
the product on the actual centralizer using
`map_productCentralizerMeasure_sliceProductEquiv` and the finite
normalization identity.

This product normalization supplies the centralizer measure for splitting
an ordinary rational term in Kottwitz, *On the λ-adic representations
associated to some simple Shimura varieties*, Invent. Math. 108 (1992),
equation (4.1), p. 660.
