# Real disintegration in trace coordinates

Let the rational algebra be finite dimensional and simple. `realLevelChart` takes a real trace tuple v, a first coordinate x, a skew element w and a unit y. It solves the hyperbolic equation for the last coordinate with the symmetric level reconstructed from v. The resulting triple has trace tuple v, and at the trace tuple of a rational level the map is `frameChart`.

`exists_measurePreserving_realLevelChart` starts with additive Haar measures dx on the real algebra and dw on the skew subspace. It gives additive Haar measure dv on the real trace tuples and multiplicative Haar measure dy on the units for which the chart sends dv times dx times dw times dy to the product of three copies of dx.

Haar uniqueness for `realLevelSkewEquiv` determines a normalization of dv, and `exists_measurePreserving_unitPlaneChart` supplies dy. First subtract the trace tuple of the line value from v. This is a translation for fixed x, so the resulting change preserves product measure. Permute the variables to group the level and skew coordinates, apply their linear equivalence, then apply the hyperbolic plane chart. Reconstruction of the symmetric line value identifies this composition with the asserted map.

`isCompact_preimage_realLevelChart` proves that a compact set of triples with invertible middle entry has compact preimage. The level, first and skew coordinates belong to continuous images of the compact set. The units are bounded by a compact preimage under the open embedding of the unit group. The chart is continuous, so its preimage is closed inside the resulting compact product.
