# Power-series coordinates on an unramified extension

Let $Q$ be a finite unramified Galois extension $K/F$ in the chosen separable
closure $\Omega$. Write $k$ and $k'$ for the residue fields. The result
`residue_degree` reads $[k':k]=[K:F]$ off the residue cardinality formula,
using strict increase of the powers of $|k|$. The lemma `integral_iff`
identifies the integral elements of $K$ with those having nonnegative
normalized additive valuation in $\Omega$. Indeed the two spectral norms
of an element of $K$ agree because its minimal polynomial over $F$ is
unchanged under the inclusion into $\Omega$.

Suppose $F$ has prime characteristic $p$ and $K$ contains the fixed field
of the kernel of an unramified finite quotient $\pi$. Then
`Covers.exists_series` supplies compatible algebra structures on $F$ and
$\Omega$ over $k$, an algebra structure on $k'$ over $k$, and an
`UnramifiedSeries` for $\pi$ over $k'/k$.

Choose the same uniformizer in $F$ and in $K$, using unramifiedness to
preserve order one. Apply `LocalDisc.nonempty` on each side. The lower
constants embed $k$ in $F$, and `discMap` sends $k'[[X]]$ into $\Omega$
through the upper integer ring. Naturality for the map of integer rings
proves compatibility on constants. The upper disc isomorphism and
`integral_iff` give integrality and the required coverage of integral
kernel-fixed elements. The image of $X$ has valuation one by normalization
on $F$. Restriction of the chosen Frobenius lift and `frobenius_disc` give
the coefficient law. Finally `Covers.powers` supplies a common exponent on
both the series and the quotient. This constructs the coordinates used to
express rationality and jet congruence in terms of coefficients.
