# Minimum adjoint zero multiplicity in a split matrix algebra

For a matrix \(X\) of size \(n\) over an algebraically closed field,
`MatrixAdjointMultiplicityStatement` gives the lower bound \(n\) on the
multiplicity of zero in the characteristic polynomial of \([X,-]\).
If that multiplicity is at most \(n\), there is an algebra automorphism
carrying \(X\) to a diagonal matrix with pairwise distinct entries.

Let \(d_a\) denote the dimension of the maximal generalized eigenspace
of \(X\) at \(a\), for each distinct eigenvalue \(a\). The decomposition
into these eigenspaces gives \(\sum_a d_a=n\).
`EndomorphismAdjointMultiplicity` bounds the adjoint zero multiplicity
below by \(\sum_a d_a^2\). Each \(d_a\) is positive, so the upper bound
\(n\) forces every \(d_a\) to be one. The ordinary eigenspaces then
coincide with the generalized ones. A choice of one basis vector per
eigenspace, indexed by the original matrix indices, gives the claimed
algebra automorphism by expressing endomorphisms in this basis.

This calculation uses the adjoint characteristic polynomial in
Harish-Chandra's definition of regularity in *Admissible invariant
distributions on reductive \(p\)-adic groups*, Introduction, printed p. 2.
