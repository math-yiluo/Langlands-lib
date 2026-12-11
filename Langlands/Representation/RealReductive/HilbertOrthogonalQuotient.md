# Closed invariant subspaces and orthogonal Hilbert quotients

For a jointly continuous Hilbert representation and a closed invariant subspace \(S\),
`HilbertRepresentation.invariantSubspace` restricts the action to \(S\).
`HilbertRepresentation.orthogonalQuotient` realizes the quotient on \(S^\perp\). If \(p\) denotes
orthogonal projection onto \(S^\perp\), its action is \(y\mapsto p(\pi(g)y)\).

The compression identity `orthogonalProjectionOnto_comp_eq_compression` follows from invariance
of \(S\). It proves equivariance of \(p\) and multiplicativity of the compressed action.
The kernel of \(p\) is \(S\) by the double orthogonal complement theorem. Joint continuity
follows by composing the original action with the inclusion and projection.

The subspace action is admissible whenever the original action is admissible. Composing with
\(S\hookrightarrow V\) injects each finite-dimensional model's space of intertwiners into the
corresponding space for \(V\).
