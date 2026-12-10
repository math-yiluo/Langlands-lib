# Regrouping the selected inversion coordinates by place

`KPSelectedPlaceRegroupStatement` concerns any finite set of inversion
coordinates and any finite set of finite places. For each inversion coordinate,
the source measure is the product of ordinary real Lebesgue measures, twice
complex Lebesgue measures, and the specified sigma-finite measures at the
selected finite places. The map `kpSelectedPlaceRegroup` reads these coordinates
by place. Its pushforward is the product of the local measures, one finite
product per real, complex or selected finite place over the inversion indices.

`measurePreserving_kpSelectedPlaceRegroup` first splits the products in each
coordinate into their infinite and finite parts and then separates the real and
complex parts. Within each part it flattens the double product to a product over
pairs, swaps the indices, and groups by the place index. The flattening equality
follows by evaluating the measures on measurable rectangles. This is a finite
product measure consequence of the local coordinate and measure definitions in
`KPSelectedPlaceHaar`.
