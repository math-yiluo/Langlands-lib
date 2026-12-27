# Averaging a moving truncation

This is a measure-theoretic calculation for turning a lattice count in a varying polytope into the volume weight of an orbital integral. It works for any countable additive group $\Gamma$ acting measurably by measure-preserving translations on $(V,\mu)$ with fundamental domain $D$.

`Truncation.hits` sums $1_B(\gamma+\xi)$ over $\gamma\in\Gamma$ in the extended nonnegative reals. For measurable $B$, Tonelli and the fundamental domain identity give
$$\int_D\sum_{\gamma\in\Gamma}1_B(\gamma+\xi)\,d\mu(\xi)=\mu(B).$$
For finite-volume $B$ this count is finite almost everywhere on $D$. Its real value `weight` (set to zero at infinity) is integrable there with the same real integral.

Suppose $P(t)\subset V$ has finite measure for every $t\in X$, its incidence set in $X\times V$ is measurable, and $f$ is a measurable complex density. Use s-finite measures $\nu$ on $X$ and $\mu$ on $V$. If $\mu(P(t))f(t)$ is integrable, `integral_average` proves integrability in $\xi$ of the inner integral below and the identity
$$\int_D\int_X \operatorname{weight}(P(t),\xi) f(t)\,d\nu(t)\,d\mu(\xi)=\int_X \mu(P(t)) f(t)\,d\nu(t).$$
Indeed, translating the incidence set and summing gives joint measurability. For each $t$ the integral over $D$ of the norm of the integrand is $\mu(P(t))|f(t)|$ by nonnegativity and the first calculation. This gives absolute integrability on the product, so Fubini and the same calculation yield the formula. No independence of the inner integral from $\xi$ is assumed.
