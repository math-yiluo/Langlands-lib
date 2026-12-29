# Invariant clopen cutoffs on the Lie algebra

`chartCutoff` proves `ChartCutoffStatement`. Fix a closed linear embedding
$\rho:G\hookrightarrow\mathrm{GL}_n$ over the local field $F$. Put $x\in U(c)$
when every coefficient of the characteristic polynomial of $d\rho(cx)$ belongs
to the valuation ring of $F$.

The coefficients above degree $n$ vanish. Each of the remaining coefficients
is continuous in $x$, and the valuation ring is clopen. Thus $U(c)$ is a finite
intersection of clopen sets. The characteristic polynomial at zero is $X^n$,
so $U(1)$ contains zero. For each $x$, continuity of $c\mapsto cx$ implies that
$cx\in U(1)$ throughout a neighborhood of zero. Intersecting with the valuation
ring and using the nontrivial punctured neighborhood filter gives a nonzero
integral $c$ with $x\in U(c)$.

Naturality of the tangent matrix and compatibility of the characteristic
polynomial with scalar extension identify this polynomial over the algebraic
closure with that of the scaled geometric tangent matrix. Stable conjugacy
preserves the latter polynomial by conjugation invariance. Injectivity of scalar
extension on polynomials gives equality over $F$. The rational adjoint action
is a special case by equivariance of extension.

For a torus chart, restrict $\rho$ to the maximal torus and extend scalars to
the algebraic closure. The representation remains a closed embedding and the
torus splits. The chart equation identifies its tangent matrix at the extended
chart coordinate with the geometric tangent matrix above. `Generic.torusSpectrum`
now equates integrality of the polynomial coefficients with integrality of
every scaled character differential. For coefficients coming from $F$,
integrality over the valuation ring after extension is equivalent to membership
in that ring by injectivity and integral closedness. This gives the required
chart criterion for the same $U(c)$ on every chart.
