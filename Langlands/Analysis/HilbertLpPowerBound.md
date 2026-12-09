# Operator norm from dyadic moments

Let \(T\) be a bounded self-adjoint operator on a complex Hilbert space,
and let \(S\) be a dense complex subspace. Fix \(A,B,C>0\). For each
\(v\in S\), suppose an almost everywhere measurable function
\(c\colon X\to[0,\infty]\) has finite \(\int c^p\,d\mu\) for every \(p>2\).
For each \(k=2^{n+1}\), suppose there is an almost everywhere measurable
\(d_k\colon X\to[0,\infty]\) with
\[
\int d_k\,d\mu\le A^k,\qquad
\int d_k^2\,d\mu\le C B^{2k},\qquad
|\langle v,T^k v\rangle|\le \int c d_k\,d\mu .
\]
Then `hilbertLpPowerBound` gives \(\|T\|\le B\).

Hölder's inequality applied to \(c d_k^{2/p}\) and \(d_k^{1-2/p}\),
followed by Cauchy–Schwarz on the first factor, bounds the matrix
moment by a constant depending on \(v,p\) times
\((A^{1-2/p}B^{2/p})^k\). The base tends to \(B\) as \(p\) decreases to
two. For a unit vector in \(S\), self-adjointness and Cauchy–Schwarz
give \(a_n^2\le a_{n+1}\) for the dyadic matrix moments \(a_n\), with
\(a_0=\|Tv\|^2\). Taking dyadic roots bounds \(\|Tv\|\) by \(B\).
Continuity extends the bound from \(S\) to the whole space.
