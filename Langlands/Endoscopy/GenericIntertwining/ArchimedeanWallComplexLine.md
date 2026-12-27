# Complex root product tests on a common line

This implements the compact orbit argument of `ArchimedeanWallComplexOrbit` for two instances of `PlanarChart` on opposite sides of a wall. It is an internal step toward the normalization in AGIKMS Appendix A.6.

For a holomorphic surjective parameter $g(z)=p(z)(J)/2$, choose a preimage of $1+i$. In a punctured neighborhood of this preimage the parameter has positive real part and nonzero imaginary part. The initial integral formula for every compact restriction therefore supplies the orbit identity. The returning operator satisfies the same formula after the canonical identification of the twice transported inducing space.

`PlanarChart.lineTests` uses opposite directions $J$ and $-w^{-1}J$ and the identity Weyl representative. The two parameters are $g$ and $-g$, and the transported circle action has the same weight $m$. On a common line, regularity of both curves and admissibility allow the compact orbit product argument in each order. The assumed density is
$$\frac{g(z)+|m|/2}{2\pi}\frac{-g(z)+|m|/2}{2\pi},$$
which is even in $g(z)$. The compact restrictions at the identity separate sections.

`PlanarChart.hasLineTests` obtains a common line from the two continuations for $J=2dH$, using $\rho(J)=2$ to exclude $d=0$ and $H=0$. The parameter is then $dz$. `angularSpectrum` is a single complex character of zero radial exponent in positive grade $n$ with the standard additive character and volume. Its density has the displayed form for $d=n$ and $m$ the character weight. `PlanarChart.angularTests` specializes the two product tests to this spectrum.
