# Boundary values of exponential differences

For the archimedean split reduction of AGIKMS v3, §2.6, pp. 52–53, one
needs to compare a translated Jacquet integral with a continued value.
The pinned formula in §2.7, Proposition 2.7.3 motivates taking the
difference before integration. The following analytic argument allows the
individual summands to lose integrability at the boundary.

`DifferenceBounds` assumes measurable complex functions $A,B$ and
nonnegative measurable real functions $H,L$ on a measure space, with
$A-B$ and $|H-L|\,|B|$ integrable. Set

$$
 I(z)=\int \left(e^{-zH(x)}A(x)-e^{-zL(x)}B(x)\right)\,d\mu(x).
$$

`analytic` proves holomorphy for $\Re z>0$ and `continuous_zero` proves
continuity at zero from that half-plane. For $\Re z\ge0$ and $|z|\le r$,
the integrand is bounded in norm by

$$
 |A-B|+2r|H-L|\,|B|.
$$

Indeed, if $|z||H-L|\le1$, factor out the second exponential and use
$|e^u-1|\le 2|u|$ on the unit disk. Otherwise each exponential has norm at
most one. Local domination now gives holomorphy via
`Langlands.Analysis.dominatedHolomorphicIntegral` and the same estimate
on a half disk gives the boundary limit by dominated convergence.

`boundary` applies the identity theorem on the right half-plane. If a
holomorphic function there agrees with $I$ near one interior point and
is continuous from that side at zero, its value at zero is $\int(A-B)$.
