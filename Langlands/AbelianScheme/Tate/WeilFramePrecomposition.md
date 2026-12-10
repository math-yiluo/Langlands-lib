# Frame transport along a field automorphism fixing the point

`weilAdelicFramePointEq_transport_precomposition` identifies transport
of a Weil-compatible adelic frame along a point-isomorphism path with
left monodromy by `pointPrecompositionAut`. Its hypotheses identify the
endpoint with the starting point and the underlying inverse point
isomorphism with the field automorphism. The identification of the
endpoints is applied to the transported frame.

The proof eliminates the equality of the points and identifies the path
by its precomposition maps on finite étale fibres. Then
`weilAdelicFrameTransport_apply` evaluates transport on each vector of
the source module and `rationalTransport_aut` computes the resulting
rational Tate monodromy. Equality on these vectors determines the frame.
