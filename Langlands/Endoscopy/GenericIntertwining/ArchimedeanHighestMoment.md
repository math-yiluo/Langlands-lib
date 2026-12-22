# Reduction to a highest moment

For a determinant shift \(\delta\) of index \(j\), let \(E\) be the
finite-dimensional space of coefficients and let \(S\) be the subspace
`meromorphicCoeffs` of coefficients whose moments extend after clearing
an entire scalar denominator. For \(H_0=Q.\mathrm{regularElement}\),
`IsHighestMoment` imposes three conditions on \(e\in E\) and a complex
weight \(c\) on the split part of \(Q\).

1. \(d(X)e-c(X)e\in S\) for all split \(X\).
2. \(d(Y)e\in S\) for all \(Y\) in the nilradical of \(Q\).
3. \(c(H_0)\ne-\delta(wH_0)\).

This predicate allows \(e\in S\). The content of `exists_highestMoment`
is that if \(S\ne E\), one can choose such an \(e\) **outside** \(S\).
The usual measure and opposite representative assumptions for the
integral enter through stability and the exceptional weight argument.

The proof uses finite-dimensional linear algebra on \(E/S\).
The split derivatives descend to commuting operators. Take an eigenspace
of \(d(H_0)\) for an eigenvalue with maximal real part. Inside it choose
a minimal nonzero subspace invariant under all the split operators. For
each such operator, a nonzero eigenspace of its restriction is again
invariant under the whole family, so it equals that minimal subspace.
Choose a nonzero vector there and lift it to \(e\). Applying a linear
functional that takes value one on its class recovers the eigenvalues
as a real-linear function of \(X\).

Any operator on the quotient with commutator \(tT=[d(H_0),T]\) for
real \(t>0\) kills the chosen vector, since otherwise it would produce
an eigenvalue of larger real part. The decomposition of the nilradical
in `ParabolicRootDecomposition`, the Lie bracket identity for left
derivatives, and nilradical stability of \(S\) give the second condition
by addition. `mem_meromorphicCoeffs_of_exceptional` gives the third.

Consequently `continuationOfHighestMoments` constructs a continuation
provided one proves \(e\in S\) for all such pairs at every positive
shift index. Indeed, the existence result then forces \(S=E\) at each
of those indices, as required by `continuationOfMoments`.
