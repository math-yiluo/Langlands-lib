# The split archimedean comparison on a convergence strip

The local coefficient convention and the pinned split integral are those
of AGIKMS v3, §2.7, Proposition 2.7.3. For the archimedean reduction in
§2.6, pp. 52–53, this module uses a difference of right translates to
evaluate the target Jacquet functional.

Let $J$ be `SL2.intertwine` and $\Omega$ be `SL2.omega`, both with the
scaled measure. Write $q(b)=\widetilde w^{-1}n(b)$ and
$D_t g(x)=g(x)-g(x n(t))$. `Split.Comparison` records integrability of the
source chart and of each intertwining integrand at $q(b)$. It also records,
for every $t$ such that $\psi(t)\ne1$, integrability of $D_t(Jf)\circ q$
and the equation

$$
 \gamma\frac{\Omega(D_t(Jf))}{1-\psi(t)}=\Omega(f).
$$

`Split.Comparison.stable` specializes this to the translation chosen in
`SL2.stableOmega`. The integrals on the two sides are ordinary integrals
of integrable functions since the additive character has norm one.

`RealRoot.comparison` and `ComplexRoot.comparison` prove this for the
actual `gammaValue` and scaled additive character with nonzero parameter
$a$. The Haar scale satisfies $c^2=|a|$ over the reals or $c=\|a\|$ over
the complex field. The section satisfies `Split.UpperLaw` and its chart
restriction is continuous and integrable. For $v$ the character exponent,
the real strip is $0<\Re(s+v)<1$ and the complex strip is
$0<\Re(s+v)<1/2$.

The proof identifies $\psi(-x)$ with the standard pairing at frequency
$-a$, using the field trace $2\Re z$ over the complex field. The chart
identity for $J$ gives the convolution evaluated in `ArchimedeanTateDensity`.
In `Split.of_transform`, the chart of $D_t$ subtracts the translate by
$-t$ in the Fourier difference convention. Scaling the measure contributes
one $c$ on the source and two on the target, one for each integration.
`gamma_density` cancels the extra $c$ and the Fourier density. The proof
uses no identification of the translated quotient with an analytic
continuation outside the convergence region of the target integral.
