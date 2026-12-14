# Large prime powers on the general linear group

Let $F$ be a nonarchimedean local field with residue field $k$. The bound `glPowerBound F r` uses `largePrimePeriodBound` with dimension $\max(r^2,r!)$. Its purpose is to control the effect of taking powers on regular conjugacy classes, uniformly in the element.

For every prime $p$ larger than this bound and every $n\geq 0$, `gl_injective_large_pow` gives injectivity of the $p^n$-power map on $\mathrm{GL}_r(F)$ by applying the unit-group result to the matrix algebra. For a central cover with kernel killed by an integer $e$ coprime to $p$, `cover_injective_large_pow` lifts injectivity. Indeed the quotient of two elements with equal powers is central, and its order divides both $p^n$ and $e$.

The theorem `regular_large_pow` proves preservation of regular semisimplicity. A separable characteristic polynomial of degree $r$ has splitting field of degree at most $r!$, since the Galois group acts faithfully on its roots. The same unit-group result now implies injectivity on the splitting field, also allowing zero. The spectral mapping inclusion sends every root to a root of the characteristic polynomial of the powered matrix. Thus this polynomial has at least $r$ distinct roots in the field. Comparing with its degree gives splitting and separability. This argument uses only elementary Galois theory and the cyclic lattice bound.
