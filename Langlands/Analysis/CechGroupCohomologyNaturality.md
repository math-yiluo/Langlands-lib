# Naturality of the equivariant Čech comparison

Let \(U\) be a family indexed by a group \(G\). Assume its ordered nerve is
stable under left translation and \(U_1\) is nonempty. For a representation
\(A\) over a field \(k\), suppose the augmented Čech complex with coefficients
in \(A\) is exact. The map
`Langlands.Analysis.cechCohomologyComparison` sends an invariant Čech
cocycle of degree \(q\) to \(H^q(G,A)\). It is surjective in every degree.

The acyclic resolution consists of the Čech cochain representations and
the short exact sequences of successive cocycles. The map composes the
connecting homomorphisms of those sequences with the map induced by the
constant-cochain isomorphism in degree zero. The epimorphism result for
acyclic resolutions gives surjectivity.

A morphism of coefficient representations acts by applying it to each
cochain value. This commutes with the differential, preserves the
constant-cochain isomorphism, and gives a compatible map of the short exact
sequences. Naturality of the connecting homomorphisms gives
`Langlands.Analysis.cechCohomologyComparison_natural`.
