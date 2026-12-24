# Extension of unramified series coordinates to local fields

Let \(D\) be a nonarchimedean local field with separable closure \(\Omega\).
For unramified series coordinates `U` with constants \(K/k\),
`laurentEmbed` extends \(U:K[[t]]\hookrightarrow\Omega\) to the fraction
field. The distinguished Frobenius acts on \(K((t))\) by the arithmetic
Frobenius of the coefficients. Each \(\tau\in\operatorname{Gal}(\Omega/D)\)
acts on this field as a power of the distinguished Frobenius, with the
same power also giving the projection of \(\tau\) to the prescribed finite
quotient. These assertions follow by applying the two action properties
of `UnramifiedSeries` to the numerator and denominator.

The restriction to \(k((t))\) is an isomorphism `baseEquiv` onto \(D\).
Indeed the distinguished Frobenius fixes the series over \(k\), and hence
every local Galois automorphism fixes their images. The Galois fixed field
theorem gives the map `baseEmbed` to \(D\) and `map_baseEmbed` expresses
its compatibility with `laurentEmbed` and the coefficient inclusion.

For surjectivity, let \(x\in D\) have nonnegative valuation in \(\Omega\).
The containment property of `U` gives \(g\in K[[t]]\) representing \(x\).
Since the distinguished Frobenius fixes \(x\), injectivity makes every
coefficient of \(g\) Frobenius invariant. Each coefficient thus comes from
\(k\) by `mem_range_of_arithmetic_fixed`, giving a power series over \(k\)
representing \(x\). If \(x\) has negative valuation, its inverse has
nonnegative valuation since the product has valuation zero. Inverting the
resulting series in \(k((t))\) proves surjectivity in the remaining case.
