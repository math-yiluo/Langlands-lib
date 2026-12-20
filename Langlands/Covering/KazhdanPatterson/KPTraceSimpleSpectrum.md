# Simple nonzero spectrum from symmetry of products of translates

Let $\pi$ be a topologically irreducible group representation by bounded linear operators on a complex normed space $H$. For a bounded operator $T$ suppose that for all $g,h$ one has

$$
T\pi(g)T\pi(h)T=T\pi(h)T\pi(g)T.
$$

`KPTraceSymmetricProducts.simpleSpectrum` proves `SimpleSpectrumStatement`. For every $z\ne 0$, if the eigenspace $E$ of $T$ at $z$ has positive finite dimension, then it has dimension one. The symmetry condition is the operator identity needed for a multiplicity calculation with spherical tests.

## Proof

First, for any nonzero $x$ and closed subspace $W$ containing all $T\pi(g)x$, the entire range of $T$ lies in $W$. Indeed, the vectors $y$ for which $T\pi(g)y\in W$ for all $g$ form a closed invariant subspace containing $x$. Apply irreducibility, then set $g=1$.

On $E$ cancel the rightmost $T$ in the symmetry identity using $z\ne0$. This shows that the operators $T\pi(g)$ commute there. Taking one group element to be the identity also shows that each preserves $E$. Fix $g$ and choose an eigenvector $x$ of the restriction of $T\pi(g)$ to $E$, using finite dimension over the complex numbers. Its eigenspace in $H$ is closed and contains $T\pi(h)x$ for every $h$ by commutation. The first argument puts the range of $T$, hence $E$, in that eigenspace. Consequently every $T\pi(g)$ acts by a scalar on $E$.

Now the line spanned by any nonzero vector in $E$ is closed and contains all its images under $T\pi(g)$. Another application of the first argument puts $E$ in the line.
