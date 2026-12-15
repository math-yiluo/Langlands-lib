# Twisted trace detection in complex signature coordinates

`complexProductTest e f` is the product of the functions `f i` in the coordinates of the topological group isomorphism `e` from a group to a finite power of the complex general linear group. The measure is the transport of the product of the given Haar measures by the inverse of `e`.

`complexProductTest_detects` concerns an irreducible continuous isometric action on a complex Hilbert space with a bounded bijective linear operator intertwining the signature twists in every coordinate. Each coordinate action must contain, through a nonzero bounded intertwiner, a complex group representation of the indicated base change infinitesimal character. The weights are strictly decreasing and the tests satisfy `HasTwistedTracesOfWeight`. The product test is integrable, its integrated operator is trace class, and the trace after composition on the right with the intertwining operator is nonzero.

## Origin and proof

This specializes `integrated_product_trace_ne`. At each coordinate, `exists_complexTwist_trace` gives the local twisted trace and a unitary intertwiner. Commuting bounded intertwiners with the vector integrals gives the required `TwistedOccurrence`. Irreducibility transports along the group isomorphism by surjectivity, and `integrate_equiv` changes variables in the product integral. Finally, the convention that `integrate` is zero for a nonintegrable test and the nonzero trace imply integrability.
