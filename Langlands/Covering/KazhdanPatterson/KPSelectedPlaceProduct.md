# Haar measure in the selected completion coordinates

`KPSelectedPlaceProductStatement` assumes a sigma-finite measure at each finite place in \(S\). It identifies the selected Haar measure with a finite product over the infinite places and the finite places in \(S\). The infinite factors transport real Lebesgue measure or twice plane Lebesgue measure to the corresponding completion. Each finite factor is the measure supplied at that place.

`measurePreserving_kpSelectedProductCoordinates` transports measure on the real and complex blocks separately by the coordinate isometries. It joins those blocks, reindexes their coordinates by the infinite places, and compares the resulting map pointwise with the inverse of `infiniteAdeleCoordinates`. It then takes the product with the identity on the selected finite block and joins the two blocks using the sum of their index types.

This is a measure-theoretic consequence of the infinite adele coordinate equivalence and the selected measure in `KPSelectedPlaceHaar`. These coordinates allow the archimedean and finite factors of the simple intertwining integral to be treated in the same product.
