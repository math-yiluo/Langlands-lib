# Conjugated minimal-polynomial evaluations in a tame Howe factorization

Let \(K/F\) be finite separable over a nonarchimedean local field, and let
\(E\) be an intermediate field. Suppose \(\gamma\) generates \(K/F\) and
\(\gamma=\delta y\), where \(y\) is a principal unit and \(\delta^N\) lies
in \(F^\times\) for an integer \(N\) invertible in \(\mathcal O_F\). Put
\(D=F(\delta)\), \(M=ED\), and \(m=[K:E]\). For an \(F\)-automorphism
\(\sigma\) of \(E\), let \(q_\gamma=\min_E(\gamma)^\sigma(\gamma)\),
where the superscript applies \(\sigma\) to the coefficients.

`howeFactorizationResultantMagnitude` proves
`HoweFactorizationResultantMagnitudeStatement`. For every \(F\)-automorphism
\(\sigma'\) of \(M\) extending \(\sigma\) and fixing \(D\) pointwise,
the spectral norms over \(F\) satisfy

\[
  \|q_\gamma\|=\|\delta\|^m
    \bigl\|\min_M(y)^{\sigma'}(y)\bigr\|.
\]

If \(\sigma\) moves an element of \(E\cap D\), the same theorem gives
\(\|q_\gamma\|=\|\delta\|^m\).

The proof passes to the normal closure of \(K/F\).
`map_aeval_conjugated_minpoly` expands \(q_\gamma\) as a product of differences
\(\gamma-\tau(\gamma)\) over the embeddings \(\tau\) extending \(\sigma\).
There are \(m\) such embeddings. Each contributes a factor of \(\|\delta\|\).
When \(\tau\) fixes \(\delta\), one can factor \(\delta\) out of the
difference, leaving \(y-\tau(y)\). When \(\tau\) moves \(\delta\),
`norm_relativeRootDifference_of_howeFactorization` gives the norm of the
difference as \(\|\gamma\|=\|\delta\|\), using that \(y\) is a unit.

If \(\sigma'\) is given, agreement on \(E\) and \(D\) is equivalent to
agreement on their compositum. The factors indexed by embeddings fixing
\(\delta\) therefore give the norm of the conjugated minimal-polynomial
evaluation at \(y\) over \(M\). If \(\sigma\) moves an element of
\(E\cap D\), no extension can fix \(\delta\), so the remaining product is
the empty product.

## Source

This is the spectral-norm form of the decomposition of the resultant
valuation in VII 3 (ii), equations (2)–(3) and the identification of the
remaining embeddings on printed pp. 888–889. It applies before imposing
unramifiedness or the order-two condition on the coefficient automorphism.
[Waldspurger (1991)](https://doi.org/10.4153/CJM-1991-049-5)
