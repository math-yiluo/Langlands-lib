# Reference transport for a Levi with a final multiplier

`OrdinaryBlockFrame` and `NormBlockFrame` record a conjugator in every linear block, in the second case between the extended element and the ordered norm. The ordinary and twisted Levi fibre criteria on all blocks give these frames independently of the chosen ambient conjugator.

For a regular semisimple reference element and no middle block, `ordinaryMultiplier_transport` and `twistedMultiplier_transport` compute the ambient centralizer maps on the product reference group. Apply the block transport identities to its image in the Levi. In product coordinates the leading terms are `leadingBaseMap` with the inverses of the frame components and `leadingUpperMap` with the components themselves. The multiplier is unchanged in the ordinary case and extended to the upper field in the twisted case. This is a consequence of the product isomorphism and regular centralizer transport in the Library.
