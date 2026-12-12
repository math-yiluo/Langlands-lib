# The energy-space resolvent of a sum of squares

Let \(D\) be a complex linear subspace of a Hilbert space \(H\), and let
\(X_i:D\to D\) be a finite family of complex linear maps. The energy space is
the closure of the graph of \(x\mapsto (X_i x)_i\) in
\(H\oplus\bigoplus_i H\), with the Hilbert product norm. Write \(J\) for the
projection of this closed graph onto its \(H\) coordinate and \(R=JJ^*\).

If \(D\) is dense, \(J\) has dense range. If the \(X_i\) are also
skew-symmetric on \(D\), their integration by parts identity extends by
continuity in the graph variable. Thus every derivative coordinate of a
graph element with first coordinate zero pairs to zero with \(D\), so \(J\)
is injective in this case.

The projection bound \(\lVert J\rVert\le 1\) gives
\(\lVert R\rVert\le 1\), and the adjoint factorization gives positivity.
Density of \(D\) suffices for \(R\) to be injective with dense range.
Indeed, \(\ker R=\ker J^*=(\operatorname{ran} J)^\perp\), and
self-adjointness gives \((\operatorname{ran} R)^\perp=\ker R\).

For \(x\in D\), the extended integration by parts identity identifies
\(J^*(x-\sum_i X_i^2x)\) with the graph element
\((x,(X_i x)_i)\). Applying \(J\) proves
\(R(x-\sum_i X_i^2x)=x\). This gives a bounded operator for use in
functional calculus for the sum of squares.
