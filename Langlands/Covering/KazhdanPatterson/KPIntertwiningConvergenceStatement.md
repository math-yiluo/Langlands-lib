# The convergence chamber of the Kazhdan–Patterson intertwining integral

`KPIntertwiningConvergenceStatement` gives the convergence assertion in
Kazhdan–Patterson Proposition I.2.3(b) for the concrete parameter-\(c\)
cover. The field \(F\) is nonarchimedean local, contains a primitive
\(n\)-th root of unity, and has \(n\ne 0\) in \(F\). The rank \(r\) is
positive. The Hilbert pairing \(H\) is the arithmetic pairing or its inverse
according to the sign convention. A supplied homomorphism from the central
kernel of the type \(A\) Steinberg projection has value \(H(x,y)^{-1}\) on
each root defect. These are the inputs to `steinbergKPCocycle`, whose extension
is equivalent to `kpPullbackCocycle` with the determinant correction and
the same parameter \(c\). The exponent condition on the coefficients follows
from membership in \(\mu_n(F)\). The diagonal formula used as a proof input to
`KPIntertwiningConvergenceAtCover` is supplied by `steinbergKPCocycle_diagonal`
with the Hilbert-symbol interchange law.

## Chamber and operator

Assume a local splitting \(D\) for the projection, as in Proposition 0.1.2
and p. 43, and fix a faithful complex coefficient character \(\epsilon\).
Let \(P\) be a continuous inducing character on a maximal abelian subgroup
of the covered torus with coefficient action \(\epsilon\). Write \(\omega\)
for its restriction to the centre of the torus preimage. Use a permutation
\(w\), a lift \(g\) of its permutation matrix, and a field unit \(\pi\) of
valuation order one. For each pair \(i<j\) such that \(w(j)<w(i)\), assume
\[
        |\omega_{ij}^n(\pi)|_{\mathbb C}<1.
\]
Here \(\omega_{ij}^n\) is given by `kpRootPowerCharacter`, using the
normalized section on the \(n\)-th power of the coroot. In the source
notation, write the positive absolute-value character on diagonal powers
using real exponents \(t_i\). The evaluation in the inequality is then
\(q^{-n(t_i-t_j)}\), with \(q\) the residue-field cardinality. The inequality
is exactly positivity of the real part on the inverted root. The test uses
roots sent to negative roots by \(w\), while the integration subgroup uses the
positive roots sent to negative roots by \(w^{-1}\).

For every Haar measure on the actual lifted radical intersection with its
Borel subspace topology, there is an equivariant complex-linear map from the
normalized principal series with datum \(P\) to that with the Weyl pullback
datum. It satisfies `HasKPIntertwiningIntegral` for that lift and measure.
Thus its formula is absolutely integrable for every vector and every
evaluation point. Changing the Haar scale rescales the map. Changing the
permutation lift by a central coefficient rescales the integrand by the
inverse coefficient scalar and gives the same convergence region.

## Source

D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*, Publ. Math. IHÉS 59
(1984). See §0.1, pp. 39, 41–43 (PDF pp. 6, 8–10), for the normalized
diagonal restriction, parameter and topology, §I.1, p. 59 (PDF p. 26), for
the real exponents of the central character, §I.2, p. 62 (PDF p. 29), for
the scalar integral and the root character, and the first sentence of
Proposition I.2.3(b), p. 63 (PDF p. 30), for the convergence assertion.
The rank-one convergence inequality is used in the proof on p. 65
(PDF p. 32). [DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)
