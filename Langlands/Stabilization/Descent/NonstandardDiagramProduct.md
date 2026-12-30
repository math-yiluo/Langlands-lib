# Induction integer of a diagram factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
III.6.1, p. 376, take the supremum of the integers of the factors of a
nonstandard triple. This enters the induction of VI.5.8, pp. 703–704.
`NonstandardDiagramProductStatement` is the binary formula for the
component expression `inductionBound` of `NonstandardBound`.

`Bound.Factor T U` embeds the root indices and simple vertices on the
second side of \(T\) into those on the second side of \(U\). These
embeddings agree on simple roots, and the root embedding respects the
Galois translates of simple roots. The vertex embedding preserves and
reflects nonzero Cartan pairings and its image is closed under links in
either direction. On each connected component the new scale function
is a positive rational multiple of the old one.

Under these hypotheses the image of each component is a full component,
its Galois orbit has the same cardinality, and the two scale functions
have the same cost. Consequently \(N(T)\le N(U)\) for the component
formula. If two such factors cover the simple vertices of \(U\), then

\[
N(U)=\max\{N(T),N(S)\}.
\]

This uses no disjointness hypothesis and includes empty diagrams. It is
a numerical criterion for diagram factors. It does not classify triples
or construct product groups.
