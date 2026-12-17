# Smooth adelic cover tests from finite fiber sums

In `Langlands.KazhdanPatterson.KPArchRadial`, `HasPureSlices` asks for an
archimedean smooth function at every point of the pure archimedean subgroup.
Near the identity of that subgroup the given function at the right translate
must agree with the smooth function evaluated on the linear projection.

`hasPureSlices_of_assembly` proves this property for a function pulling
back to a product of factors satisfying `kpTraceSmoothAt` at the infinite
places. Choose a lift of the point to the product, multiply its smooth local
slices and use openness of the assembly to get a common neighborhood.
The place evaluation of the linear projection gives the required coordinate
identities. In particular `archCoverPower_slices` applies this argument to
the matching power family over a totally complex field using `coverPower_input`.

`coverAssembly_finite_ker` embeds the kernel of the adelic assembly into
the kernel of the finite projection by taking the second coordinate.
`coverFiber_test` uses this finite sum construction with a continuous
compactly supported function having pure slices and a continuous compactly
supported finite factor with an identity neighborhood of right periods.
The result is a cover test function. Indeed, in the archimedean directions
take a sum of the slices weighted by the finite values. In the finite
directions each right period of the finite factor works simultaneously in
every summand. The continuity and compact support results for `fiberSum`
and `kpTrace_test_of_smooth` complete the verification, including a left
level. These are internal consequences of the product coordinates for the
cover and the smooth test criterion.
