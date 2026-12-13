# The smooth compact test on the ambient algebra

For a continuous compact weight $w$ on the zero group and a smooth test $f$, put
$$g(X)=\int w(x)f(x^{-1}s\exp(X)x)\,d\mu(x)$$
on the zero group's Lie algebra. The chart criterion in `Schwartz` gives smoothness of $f$ in the linear realization. Parametrize the conjugator near $x_0$ by $x_0\exp Z$ and treat the scalar $w(x)$ as another independent variable. This makes the integrand a jointly smooth function of the two parameters and $X$. By `FixedSupportTestFamily` all its derivatives in $X$ are jointly continuous. Substituting the continuous parameters recovers the family in the integral. The fixed compact support in $x$ therefore allows `DistributionFamilyIntegral` to prove smoothness of $g$.

Choose a linear projection onto this Lie algebra. Extend $g$ by precomposing with the projection and multiply by a smooth cutoff supported in a bounded ball. The cutoff is one on the compact set supplied by `compact_descent_log` for the product of the support of $w$, the support of $f$ and the inverse support of $w$.

Indeed, for $l$ in the connected centralizer, the integrand at $\operatorname{Ad}(l^{-1})X$ equals $w(x)f((lx)^{-1}s\exp(X)lx)$ by equivariance of the exponential. If this is nonzero, then $l^{-1}s\exp(X)l$ belongs to that product set. For all sufficiently small $X$ the cutoff therefore preserves the integral for every $l$, including the case when the integrand vanishes identically. The construction uses no Cartan choice.
