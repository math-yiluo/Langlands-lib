# Fourier kernel of the real spherical correction

Take the split torus in $\mathrm{SL}_2(\mathbb R)$ in the coordinate
$H=\log|u|$ of $\operatorname{diag}(u,u^{-1})$. The positive root is $2$,
the coroot is $1$, and the dual parameter in `axis` is $2\pi i t$.
Lebesgue measure on both lines gives the Fourier convention
$\mathcal F h(t)=\int e^{-2\pi ixt}h(x)\,dx$.

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, IX.5.4, p. 1070, give the series for $\Gamma_1$ between
(4) and (5). `KernelStatement` uses `GammaOneSeriesStatement`, including
the natural ordering of this series and the removable value at zero in
`gammaOneReg`. The kernel is
$$
  \kappa(x)=\frac{1}{2(1+e^{|x|})}.
$$
The statement gives its integrability and
$\mathcal F\kappa(t)=\Gamma_1(2\pi i t)$.
Indeed, on the positive half-line the factor $1/(1+e^x)$ has a geometric
expansion in $e^{-x}$. Combining the two half-lines gives the terms
$(-1)^{k+1}k/(k^2+4\pi^2 t^2)$.

For a Schwartz height profile $h$, `weightedTrace` takes the input
trace $\mathcal F^{-1}h$ times $-\Gamma_1(2\pi i t)$. This sign uses the
two chamber denominators of `Archimedean.RhoFamily`, with the upper
member $1$ and the opposite member $c(s)$ for the even real root.
The quotient $(1-c(s))/s$ contributes $-c'(0)$. This is the convention
of the family in IX.5.4 (2), which differs in sign in rank one from
the printed (4) as explained in the page for `RhoFamily`.
Here this scalar is part of the definition. Identifying a principal
series trace with a particular height profile is a separate step.

The statement gives integrability of this weighted trace and its height
coefficient
$$
  \mathcal F(\mathrm{weightedTrace}(h))(H)
    =-\int_{\mathbb R}\kappa(x)h(H+x)\,dx .
$$
This is the term to subtract in the ordinary invariant integral.
