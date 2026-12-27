# The complex scalar on polarized powers

This module gives the rational calculation for the complex rank-one kernel in the same-Levi normalization of AGIKMS, Appendix A.6, p. 151. It is an internal formula for the scalar associated to powers of bidegree $(p,q)$ and angular weight $p-q$. Identification with an integral is a separate step.

Write $F_j(t)=\prod_{i=0}^{j-1}(t-i)$. The planar-volume expression `momentScalar` is

$$
K(p,q,t)=\pi\frac{F_p(t-q-1)}{F_{p+1}(t)}.
$$

For nonreal $t$, the boundary values at $p=0$ or $q=0$ are $\pi/t$. The recurrence is

$$
K(p+1,q+1,t)=K(p,q+1,t)-\frac{q+1}{t}K(p,q,t-1).
$$

The proof splits off the first and last factors of each falling factorial and clears the nonzero denominators.

With the factor two for the standard complex self-dual measure, `eigenvalue` is $E(p,q,s)=2K(p,q,s+(p+q)/2)$. `opposite` gives, when $\operatorname{Im}s\ne0$,

$$
 E(p,q,s)E(p,q,-s)=\mathrm{inducedPair}(|p-q|,s)^{-1}.
$$

Indeed, if $t+u=p+q$, reflection of the finite product gives $F_p(t-q-1)=(-1)^p F_p(u)$. The two signs cancel, leaving $(2\pi)^2/((t-p)(u-p))$. This is the reciprocal of the density for a single complex character evaluated at its shifted argument. The composition with any analytic spectral variable is meromorphic, and the scalar is continuous at every nonreal parameter.
