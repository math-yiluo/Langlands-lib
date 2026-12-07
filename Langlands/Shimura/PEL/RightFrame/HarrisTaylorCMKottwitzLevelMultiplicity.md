# Finite-level multiplicity spaces in the Harris quotient

For a compact open finite-adelic level \(J\), the real convolution operators on
the \(J\)-fixed subspace of the compact rational quotient are compact.
`levelFixedMultiplicitySpace` is the subspace of \(J\)-fixed vectors in the
real multiplicity space of a closed subspace of the quotient representation.
`finiteDimensional_levelFixedMultiplicitySpace` applies this compactness to
the multiplicity space of an irreducible real representation with a chosen
unit vector \(w_0\). The multiplicity space consists of the values at \(w_0\)
of the bounded real intertwiners with range in a closed subspace of the
\(J\)-fixed vectors.

The proof compresses a compact real convolution operator to the multiplicity
space using its inclusion and the adjoint inclusion. Schur orthogonality
identifies that compression with a scalar multiple of the identity. Its
scalar is the integral of the convolution weight against the matrix
coefficient of \(w_0\). A normalized weight supported near the identity makes
the integral nonzero because the matrix coefficient is continuous and equals
one there. Thus the identity of the multiplicity space is compact, which
implies finite dimension.

`multiplicitySpace_inf_levelFixed` identifies this space, for the intersection
of a closed summand with the \(J\)-fixed space, with the \(J\)-fixed vectors of
the summand's full multiplicity space. Finite translations commute with the
real action, so a translated intertwiner is again a real intertwiner. If the
value at \(w_0\) is fixed by \(J\), the evaluation isometry implies the
translated intertwiner equals the original on all vectors.
