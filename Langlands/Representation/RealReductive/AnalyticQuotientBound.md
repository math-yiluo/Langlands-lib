# Local lower bound for analytic quotients

Let $S$ be a finite-dimensional complex vector space of complex-valued real analytic functions on a real normed space $E$, and $f_n$ a family of nonzero elements of $S$. Fix an ultrafilter on the index type and a nonempty open set $U$ in $E$. Suppose for each $x\in U$ the denominators $D(x,n,y)$ have a nonzero limit along the product of the ultrafilter with the neighborhood filter of $x$ in the variable $y$.

`exists_analytic_quotient_lower_bound` gives a center $x\in U$, a scalar $|c|\le 1$ and $\varepsilon>0$ such that eventually in that product filter
$$
 \varepsilon |f_n(0)|\le \operatorname{Re}\left(c\frac{f_n(y)}{D(x,n,y)}\right).
$$

Choose a finite basis and let $r_n>0$ be the norm of the coefficient vector. Compactness of the unit sphere gives an ultrafilter limit of the normalized vectors, representing a nonzero $g\in S$. Evaluation is continuous jointly in the coefficients and the point by the finite sum formula. Thus $f_n(y)/r_n$ tends to $g(x)$ when $y$ tends to $x$ in the product filter. By `AnalyticOnNhd.eq_of_eventuallyEq` there is an $x\in U$ with $g(x)\ne 0$. At this center, multiply the limiting quotient by the inverse of that quotient divided by its modulus, giving a positive real part $q$. Choose $\varepsilon=q/(|g(0)|+1)$. The strict inequality $\varepsilon|g(0)|<q$ persists eventually for the normalized functions. Cancelling $r_n$ yields the conclusion.
