# Moving cutoffs for finite sums of exponential tails

`HasThresholdExpansion` concerns tails $w(a,i)$ in a complex inner product space and boundary vectors $b_{ji}$ in a second such space. Components at distinct indices $j$ are mutually orthogonal. The rates $d_{ji}$ are positive, and $q_j=s_i+d_{ji}^2$ when $b_{ji}\ne0$. For $a,c\ge0$ the assumed Gram formula is

$$
 \langle w(a,i), w(c,k)\rangle = \sum_j\int_{\max(a,c)}^\infty
 e^{-(d_{ji}+d_{jk})t}\langle b_{ji},b_{jk}\rangle\,dt.
$$

This is the overlap identity for sums of exponential modes beyond two cutoffs. The tails need only satisfy these pairings, so the estimate applies also to tails obtained as complementary projections on an automorphic quotient.

`exists_exponentialTails` constructs a model for any family of individual modes, using the functions $1_{t>a}e^{-dt}b$ in $L^2$ of the real line. Exponential integrability gives their classes, and the intersection of the two half-lines gives the pairing. `gram` takes these models separately for each $j$ at cutoff zero to supply the tail components required by `HasThresholdTailGram` whenever the original Gram matrix splits into a compression and the tails at zero.

For a finite family of rows and coefficients $x$, write $W(a)x=\sum_i x_i w(a,i)$. Assume $\sum_i x_i\sum_j b_{ji}=0$. The proof of `strip_bound` uses the same model indexed by all pairs $(j,i)$, assigning the coefficient $x_i$ to each. Orthogonality kills all terms between different $j$, giving the original pairings at both cutoffs. The single-mode estimate in `ExponentialTailStrip` on the enlarged index set therefore gives $\|W(0)x-W(a)x\|^2\le C_x a^3$ for $a\ge0$.

Suppose the tails at zero are orthogonal to a subspace $S$. If the tails at $A|t|$ are orthogonal to both $S$ and $T(t)S$ near zero for some $A\ge0$, `negligibleBoundary` uses $W(A|t|)x$ as the approximant to $W(0)x$. The cubic bound gives the required error $o(|t|)$.
