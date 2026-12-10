# Completion of a partial spherical quotient

Let \(\chi\) be a Hecke character of absolute exponent \(\beta\), so that
\(|\chi(a)|=|a|^\beta\) on the ideles, and let \(\Lambda\) be its completed
L-function. For a finite set \(S\) of finite places, write \(D_S\) for the
product of the reciprocal local factors at \(S\) and at all infinite places.
`HasKPPartialSphericalCompletion` specifies presentations of the archimedean
components with two properties. The product \(D_S(s)\) is nonzero when
\(\beta+\operatorname{Re}s>0\). On a right half-plane independent of \(S\),
\(\Lambda(s)\) is nonzero and the partial spherical factor \(P_S\) satisfies
\[
\Lambda(s+1)P_S(s)=\Lambda(s)\frac{D_S(s)}{D_S(s+1)}.
\]

`exists_kpPartialSphericalFactor_completion` uses the presentations in
`IsCompletedLFunction`. Comparing the norms of the local characters on
positive scalars identifies the real part of each archimedean exponent with
\(\beta\). The Gamma arguments then have positive real part when
\(\beta+\operatorname{Re}s>0\). The same inequality bounds each finite Euler
coefficient in absolute value by a number strictly less than one.

On the common half-plane of absolute convergence, the finite Euler product
outside \(S\) equals \(\Lambda(s)D_S(s)\) by splitting off the factors in \(S\).
`kpPartialSphericalFactor_completion_of_hasProd` takes the Euler product for
prescribed archimedean presentations and proves the comparison by taking the
quotient at \(s\) and \(s+1\). This is the one-root Euler product comparison for
the normalizing factors in Kazhdan and Patterson, *Metaplectic forms*,
Proposition I.2.4 and Proposition II.1.2.
