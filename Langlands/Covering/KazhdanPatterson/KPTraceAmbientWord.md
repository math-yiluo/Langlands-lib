# Linear words before cuspidal compression

`kpTraceLinearLetter` is the local Schwartz–Bruhat function underlying a
letter of `kpTraceLinearWord`, with the Hecke involution for the adjoint
flag. `kpTraceAmbientLetter` integrates this function against the canonical
right action along `kpLinearPlaceMap` using the spherical Haar measure.
`kpTraceAmbientWord` takes the ordered product on the full canonical
$L^2$ space.

For every cuspidal realization closure the orthogonal projection intertwines
this action with the corresponding `kpTraceLinearWord`. For one letter,
`FiniteAdelicGL.localGL_topology_eq` transports continuity of the orbit to
the topology used for the spherical Hecke algebra. The test times the orbit
is integrable. Move the projection inside the integral and use
`starProjection_map_comm` for the invariant subspace and the isometric
canonical action. Induction then proves the assertion for products.

`kpTraceAmbientWord.compression` applies the projection formula to the
image of an arbitrary bounded operator. `kpTraceLinearWordTrace.eq_tsum`
rewrites the selected sum of traces using compressions of the composed
operator. For a constant selector equal to the chosen value, all summands
contribute. If the compression of the composition to the full cuspidal
subspace is trace class, `kpLinearCompression_hasSum` gives its trace as
the value of that sum in `kpTraceLinearWordTrace.const`.
