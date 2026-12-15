# Linear word traces from local hypotheses

`kpTraceLinearRegularity` collects three conditions on local factors for the ordinary group. The infinite factors satisfy `kpTraceLinearArchSmooth`, all finite factors are locally constant, and at least one finite factor satisfies `kpTraceLinearAt`. The last condition writes the factor over the completion at the finite place and requires `kpTraceLinearSupercusp` there.

`kpTrace_linearTensor_test` assumes continuous compactly supported local factors equal to the prescribed level indicators cofinitely. It derives continuity and compact support of the full adelic tensor. In `kpTraceProjectedProduct.global` take the identity as local projection and the inverse of the adelic homeomorphism as the proper map. The level indicators give both normalization and the restriction on projected supports. Compactness of the levels cofinitely follows from `kpTrace_compact_open_levels`.

With these assumptions and a central cutoff and continuous character, `kpTraceLinearRegularity.word` constructs a single trace class operator on the canonical automorphic Hilbert space with cuspidal image. It realizes the normalized split and cutoff integral. For every ordered list of spherical letters outside the chosen finite set, the corresponding inserted tensor has operator trace `kpTraceLinearWordTrace` for this operator with constant real parameter.

Indeed `kpTraceLinearArchSmooth.test` gives the adelic test function property, and `kpTraceLinearSupercusp.slices` gives the vanishing constant terms of all translates at the distinguished place. Apply `kpTraceLinearSlices.cutOperator` and then `kpTraceLinearInsert.trace`. The Haar measure here is the image of the norm one group scheme Haar measure, with invariance supplied by `kpTraceLinearUnitary.haar`.
