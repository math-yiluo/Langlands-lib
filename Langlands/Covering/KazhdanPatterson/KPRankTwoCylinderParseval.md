# Fourier coefficients on a compact group times a real axis

Let $G$ be a second countable compact Hausdorff abelian group with Haar
probability measure. For a continuous compactly supported function $f$ on
$\mathbb R\times G$, `splitHeightCoeff` takes the coefficient of the compact
variable against a character $\chi$. As a function of height $t$ it is
continuous by integration over the compact group. Its support lies in the
projection of the support of $f$. `splitCylinderFourier` then takes its real
Fourier transform with phase $e^{-2\pi i ts}$. These coordinates are suited
to the degree map of the split torus quotient.

For two such tests, `hasSum_splitCylinderFourier` gives
$$
\sum_\chi \int_{\mathbb R} \widehat f(\chi,s)\overline{\widehat g(\chi,s)}\,ds
= \int_{\mathbb R}\int_G f(t,x)\overline{g(t,x)}\,dx\,dt.
$$
Apply `hasSum_splitCompactCoeff` at every height and integrate with dominated
convergence. The two squared coefficient norms dominate the absolute value
of each product. Their sums are integrable by compact Parseval and Fubini.
For each character the real Plancherel identity follows from
`Lp.inner_fourier_eq` and `Langlands.Analysis.ae_fourier_toLp_eq`.

`splitCylinderFourier_integrable` uses integrability of inner products of
$L^2$ functions. Applying the squared norm formula to both functions and
bounding the product as before proves `summable_splitCylinderFourier`,
which sums the integrals of the absolute values.
