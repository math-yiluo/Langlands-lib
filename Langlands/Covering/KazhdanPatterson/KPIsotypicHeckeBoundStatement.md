# Bounding the local Hecke algebra on an isotypic Hilbert space

Let \(G\) be a topological group, \(\pi\) a unitary action on a complex
Hilbert space \(E\), and \(\tau\) a smooth admissible representation on
\(W\). Suppose the sum of the images of the algebraic intertwiners from
\(W\) into \(E\) is dense. At a compact open subgroup \(K\), write
\(d=\dim W^K\). The algebra \(A\) is the unital star algebra generated
by compressing all translations \(\pi(g)\) to \(E^K\), as defined in
`FixedVectorOperatorAlgebra`.

`KPIsotypicHeckeBoundStatement` asserts that \(A\) is finite dimensional
of dimension at most \(d^2\). In particular when \(d\leq 1\) every
operator in \(A\) is a scalar. The hypothesis on the intertwiners allows
arbitrary multiplicities and does not require \(\tau\) irreducible.

This is an internal local input for the finite-level algebra in
`KPDiscreteFixedSpaceOccurrenceStatement`. The bound comes from comparing
operators with endomorphisms of \(W^K\) through all intertwiners. The
identity `UnitaryOccurrence.map_averageMap` relates smooth averaging on
\(W\) to orthogonal projection on \(E\). In particular the comparison
applies to the density condition in `IsKPL2RightTranslationIsotypic` on
restricting the Hilbert action to its closed summand.
