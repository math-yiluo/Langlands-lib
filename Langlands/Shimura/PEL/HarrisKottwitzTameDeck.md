# Tame arrows inducing the full deck transformations

For two small Harris levels with the same hyperspecial factor, the tame inclusion gives the full inclusion by taking the product. Normality of the tame inclusion gives normality of the full inclusion, and conversely.

A full deck transformation is given by inverse translation by an element of the coarse product level. `cmSmallTameNormalInverseArrow` takes the tame component of that element and forms the corresponding tame inverse translation at the fine level. Multiplying its full transporter by the inverse of the omitted hyperspecial component gives the original full transporter. The omitted factor belongs to the fine level. Thus `cmSmallTameNormalInverseArrow_map_eq` identifies the two morphisms in a represented tower where translations by elements of the fine level act as the identity. This realizes the deck action using only arrows of the tame integral tower.
