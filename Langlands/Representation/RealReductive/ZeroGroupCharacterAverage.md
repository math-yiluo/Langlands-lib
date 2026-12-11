# Character comparison on the identity component of the zero group

`identityComponentManifoldTest` restricts a smooth compactly supported test to
the identity component. Its smoothness follows from compatibility of the
exponential maps in the two groups. Compact support follows because the
identity component is closed.

Let \(R\) be an inner-type real reductive group, let \(G_0\) be its zero group,
and let \(H=G_0^\circ\). In `exists_identityComponent_sum_character_eq_smul`,
the restriction of \(\delta\) to \(G_0\) is irreducible and unitary, and \(\tau\)
is identified by a linear isometric equivalence with a nonzero closed
\(H\)-invariant subspace of that restriction. The theorem uses a regular
character function of \(\delta\) for the Haar measure on \(G_0\) and a regular
character function of \(\tau\) for the induced measure on the zero group of
\(H\). That last zero group is all of \(H\) under `fullSliceEquiv`. On regular
elements of \(H\), summing the constituent character on conjugates indexed by
\(G_0/H\) gives a constant multiple of the character of \(\delta\). The
constant has real part at least one.

The proof uses `extendTestFunction` to turn a smooth compactly supported test
on \(G_0\) into a test with the required covariance on \(G\). For the
constituent trace, it restricts the test to \(H\), uses `fullSliceEquiv` to
identify the measures, and transports the integrated operator by the linear
isometric equivalence. `operatorTrace_isometryConj` preserves the trace in
this last step. The two trace identities satisfy the hypotheses of
`exists_sum_conjugates_eq_smul_of_manifoldTrace`.
