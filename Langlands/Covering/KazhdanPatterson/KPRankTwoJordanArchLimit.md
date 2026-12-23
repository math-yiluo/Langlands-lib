# Limit of the Jordan idèle cutoff under archimedean cancellation

Let $w$ be an infinite place and $\sigma$ an additive Haar measure there. Write $I$ for the idèles, $A$ for the adèles, $\mu$ for Haar measure on $I$ and $\nu$ for Haar measure on $I^1$. For a test $f$ on $A\times X$ and a real shift $\beta$ on $X$, `jordanArchCutoff` is the function
$$
H_r(x,k)=\mathbf 1_{\log|x|\ge\beta(k)-2r} f(x,k),\qquad x\in I.
$$
Here the argument of $f$ is the adèlic value of $x$. Assume `JordanArchCancellation` for $f$ and write $\Psi$ for `jordanArchPrimitive`.

`exists_jordanArchCutoff_boundary` gives a constant $c>0$ independent of the shift, test, radius and parameter. Whenever the left integrand is integrable against the weighted measure, it gives
$$
\int_I H_r(x,k)|x|\,d\mu(x)=c|t|\int_{I^1}\Psi(tu,k)\,d\nu(u),
\qquad t=\operatorname{splitIdele}(\beta(k)-2r).
$$
Indeed, use `exists_jordanIdeleMeasure_archProduct` with this translate. At $x=tuj(z)$ the threshold is equivalent to $\|z\|\ge 1$, since the normalized local absolute value is a positive power of the norm. Fubini's theorem and the embedding of the units into $F_w$ reduce the inner integral to the exterior of the open unit ball. This set lies in the units, so the restriction of the measure loses no points. Cancellation identifies the exterior integral with $\Psi(tu,k)$.

In `exists_tendsto_jordanArchCutoff`, $X$ is compact Hausdorff and second countable with a finite Borel measure $\kappa$. Normalize $\nu$ and an additive Haar measure $\rho$ on $A$ by covolume one for the principal idèles and principal adèles respectively. For continuous $\beta$ and continuous compactly supported $f$ satisfying cancellation, assume eventual integrability of $H_r$ on the weighted product. Then
$$
\lim_{r\to+\infty}\int_{I\times X} H_r(x,k)|x|\,d\mu(x)\,d\kappa(k)
=c\int_X\int_A\Psi(y,k)\,d\rho(y)\,d\kappa(k).
$$
For each sufficiently large radius, Fubini gives integrable sections for almost all $k$. Apply the first identity on these sections. The primitive is continuous and compactly supported by `KPRankTwoJordanArchCancellation`, so `tendsto_integral_jordanBoundaryMean` gives the limit.
