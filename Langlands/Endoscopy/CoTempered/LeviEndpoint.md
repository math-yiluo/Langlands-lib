# Levi transfer at the split orthogonal endpoint

`LeviEndpointStatement` specializes the paired Levi comparison to a presentation
whose residual key is the split group of dimension zero. This is an internal
boundary case for the application of the scalar relation in AGIKMS, §6.3,
Lemma 6.3.1, in the normalization of §1.10. It follows from the degree formula
for the residual parameter, the triviality of the point group, and the same
matching and trace factorization used in `LeviCyclesStatement`.

The hypothesis `TrivialEndpoint` gives the trivial group of points. The
identity subgroup has index one. The packet row retains index two because
its kind is even orthogonal. In particular `pairedTrace` and `LeviFactors.trace`
both continue to use the reciprocal of two. Passing to subgroup indices
would also require changing the test coordinates as in `LocalIndex`.

For every Weyl element and residual parameter component the determinant
is zero, all tests satisfy the component support condition, and the
unshifted representative satisfies `DetCompatible`. The identity acts on
both labels and occurrences. Given signed lifts, involutive block twists
and `LeviCycles.Formula` at this representative, the full product identity
holds. The orbital identities and trace normalization in that formula are
hypotheses. No outer representative of O(0) is required.
