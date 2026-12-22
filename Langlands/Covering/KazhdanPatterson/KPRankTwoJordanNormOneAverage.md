# The mean on small idèle norm fibres

Let $I^1$ be the norm-one idèles of $F$. Give $F^\times$ covolume one in $I^1$ for Haar measure $\nu$, and $F$ covolume one in the adèles for additive Haar measure $\mu$. For a continuous compactly supported function $f$ on the adèles with values in a real Banach space, `jordanNormOneAverage` is
$$
M_f(t)=|t|\int_{I^1} f(tu)\,d\nu(u).
$$
Then `tendsto_jordanNormOneAverage` proves
$$
\lim_{|t|\to0} M_f(t)=\int_{\mathbb A_F}f(y)\,d\mu(y).
$$
This is the norm fibre average needed for the boundary of a Jordan integral.

The integrand has compact support on $I^1$ by `isCompact_preimage_jordanNormOneValue` applied to the support closure of the dilated test. Unfolding against a principal fundamental domain $B$ expresses the integral before scaling as the integral of $\Theta_f(tu)$ over $B$, where $\Theta_f$ is `jordanTheta` in `KPRankTwoJordanRiemannSum`. Unfolding the sum of norms proves absolute integrability. Since $|tu|=|t|$, the error bound from `tendsto_jordanTheta` holds simultaneously for every $u$ as soon as $|t|$ is sufficiently small. Integrating it over $B$ preserves the bound since $\nu(B)=1$.
