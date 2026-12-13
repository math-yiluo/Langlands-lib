# Regular values on a transverse intertwining line

`HasMeromorphicLineTrace I f S` means that a meromorphic function on the complex plane
agrees with `I` on some right half-plane and is analytic with value `f z` at each
`z ∈ S`. This records actual values at points where the continuation is holomorphic.

`intertwiningOperator_lineTrace` applies to the evaluation at a fixed adelic point of
the ordinary intertwining operator. Suppose a scalar model `H` is meromorphic in
linear coordinates with holomorphy domain `E` and agrees with the evaluation for
sufficiently regular parameters. For a transverse, eventually regular direction
`v`, the ordinary evaluation along `z ↦ z • v` has the trace `H (z • v)` at every
point with `z • v ∈ E`.

The proof combines `intertwiningRootHyperplaneContinuation` and
`intertwiningRegularHolomorphy`. The finite expansion with local root denominators
provides a second scalar model. If the expansion is empty the second model is zero.
Both models agree in a common regular region, which is open in linear coordinates
and nonempty by eventual regularity of the line. `HasRootHyperplanePoles.transfer_of_open`
uses the meromorphic identity theorem on the intersection of the holomorphy domains.
This intersection is dense in coordinates, so the local clearing identities extend
to the holomorphy domain of `H`.

`HasRootHyperplanePoles.lineTrace` adjoins the regular region to that domain, using
holomorphy of the ordinary evaluation there. It applies
`exists_meromorphic_smul_line_of_hasRootHyperplanePoles` to the enlarged domain.
On the open preimage of the original domain the resulting function agrees locally
with the holomorphic composition in linear coordinates, proving analyticity there.
