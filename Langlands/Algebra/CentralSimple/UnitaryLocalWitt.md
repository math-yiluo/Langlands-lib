# Local Hermitian adjoints and the antidiagonal form

Let \(K\) be a nonarchimedean local field and
\(L/K\) a separable quadratic field extension, with \(c\) the nontrivial
automorphism. `exists_gram_congruence_scalar` takes an invertible
Hermitian Gram matrix \(H\) over \(L\) of size \(n\), with conjugate
transpose \(X\mapsto X^*\) given by \(c\). In odd dimension, or when the
signed determinant \((-1)^{\lfloor n/2\rfloor}\det H\) is a norm
\(c(b)b\), it gives an invertible \(P\) with \(P^*HP\) a nonzero scalar
multiple of the antidiagonal unit matrix \(J=\texttt{maxWittGram}\ L\ n\).

`exists_local_hyperbolicDecomposition` supplies a hyperbolic decomposition
with middle dimension at most two. In odd dimension the
middle dimension is one. Its Gram entry is nonzero and fixed by \(c\).
Scaling one vector in each hyperbolic pair by that entry makes the block
Gram a common scalar times the Gram with middle entry one. In even
dimension `completeOfSignedDeterminant` uses the norm hypothesis to
make the middle dimension zero, yielding a congruence to \(J\) itself.

`blockOrder` places the first vectors of the hyperbolic pairs before the
middle coordinates and the second vectors in reverse order after them.
The hyperbolic blocks with middle dimension zero or one and middle Gram
the identity then give \(J\). `det_maxWittGram` computes its determinant
as \((-1)^{\lfloor n/2\rfloor}\) from the standard blocks.

`exists_basisChange_adjoint` applies the congruence to each of two forms
meeting the stated conditions. Scaling a Gram matrix by a nonzero scalar
leaves the adjoint \(X\mapsto H^{-1}X^*H\) unchanged. Composing the two
coordinate changes through the adjoint for \(J\) gives an inner
isomorphism intertwining the supplied adjoints.

The proof specializes the Library's `LocalHermitianWitt` decomposition and
completion lemmas to antidiagonal matrix coordinates. This is the local
Hermitian comparison used in Kneser, *Lectures on Galois Cohomology of
Classical Groups* (1969), §5.7, printed p. 87 (PDF p. 93).
