# The boundary mean with a variable height shift

Let $X$ be compact, $\beta:X\to\mathbb R$ continuous, and $f$ continuous with compact support on $\mathbb A_F\times X$. Write $s$ for the logarithmic norm section `splitIdele`. At the boundary $t_r(k)=s(\beta(k)-2r)$ of the shifted Jordan truncation, `jordanBoundaryMean` is
$$
M_r(k)=|t_r(k)|\int_{I^1}f(t_r(k)u,k)\,d\nu(u).
$$
Use the covolume-one normalizations on $I^1$ and $\mathbb A_F$ from `KPRankTwoJordanNormOneAverage`.

`tendstoUniformly_jordanBoundaryMean` proves that $M_r(k)$ tends uniformly in $k$ to $\int_{\mathbb A_F}f(y,k)\,d\mu(y)$ as $r\to+\infty$. Indeed $\beta$ has an upper bound on $X$, so $|t_r(k)|$ tends to zero uniformly. View the test as a continuous map into $C(X,\mathbb C)$ with compact support contained in the projection of its support closure. Apply `tendsto_jordanNormOneAverage` to this Banach space and evaluate at $k$. Evaluation commutes with both integrals and is bounded by the supremum norm.

For second countable $X$ with its Borel structure, any finite measure $\kappa$ on $X$ and s-finite $\nu$, `tendsto_integral_jordanBoundaryMean` gives
$$
\lim_{r\to+\infty}\int_X M_r(k)\,d\kappa(k)=\int_X\int_{\mathbb A_F} f(y,k)\,d\mu(y)\,d\kappa(k).
$$
The limit function is continuous by the same evaluation argument. The approximating functions are measurable by parameter integration. Uniform convergence gives an eventual integrable bound by one plus the norm of the limit, so dominated convergence applies.
