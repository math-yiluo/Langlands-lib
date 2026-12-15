# Polynomial roots near the identity in a finite algebra

Let $R$ be a nonzero finite-dimensional semisimple algebra over a characteristic-zero nonarchimedean local field $F$, with its module topology. Suppose $n$ is a natural number nonzero in $F$. `kpSmallPolynomialRoots` proves `KPSmallPolynomialRootsStatement`.

* Every $x$ sufficiently close to $1$ belongs to $F[x^n]$.
* For some neighborhood $W$ of $1$, every $y$ in the closure of the union of the conjugates of $W$ admits $w\in F[y]$ with $w^n=y$.

This internal result supplies polynomial roots for local power transfer. In a finite algebra norm, $f(t)=t-n^{-1}t^n$ has zero strict derivative at $1$, so it is $1/2$-Lipschitz on a compact neighborhood $J$ of $1$. Take $x$ within half the radius of a ball about $1$ contained in $J$. Choose $t$ nearest to $x$ in $J\cap F[x^n]$, using closedness of the finite-dimensional subspace. Its distance to $x$ is at most that of $1$. Then $f(t)+n^{-1}x^n$ belongs to the same algebra, is at most half as far from $x$, and remains in $J$ by the triangle inequality. Minimality forces $t=x$.

The power map sends the neighborhood filter at $1$ onto itself by surjectivity of its strict derivative. Thus the polynomial-root locus contains a neighborhood of $1$. Its interior is invariant under conjugation by transport of polynomial evaluation. Applying `kpInvariantClopenAtOne` inside that interior gives the second assertion.
