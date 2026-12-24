# Traced root powers on deck orbits

Choose a $k$-basis $(b_i)$ of $K$ and let $(b_i^*)$ be its trace-dual basis. On either chart define

$$
R_{ij}=\operatorname{Tr}(b_i z_1^j),
$$

where $1$ indexes the identity automorphism. Here the trace sums the semilinear Galois translates. By `traceRoot_piece` the same formula on the two charts gives a homogeneous expression of degree $j$.

The identity $x=\sum_i b_i^*\operatorname{Tr}(b_i x)$ holds throughout the split coordinate ring. Indeed, by Galois descent it suffices to prove it for a scalar times a fixed element, when it follows from the trace-dual expansion of the scalar. Applying transport by $\sigma$ to the formula for $z_1^j$ gives `traceRoot_sum`,

$$
z_\sigma^j=\sum_i \sigma(b_i^*)R_{ij}.
$$

Suppose $n>0$ and $[K:k]>1$. For a point $f$ over a field extension of $K$, `traceRoot_separates` considers weights $c_\xi$ on the deck group. Assume the weighted sums of the values of $R_{ij}$ on the inverse translates of $f$ vanish for all $i$ and $0\le j<n$. Then $c_1=0$.

To prove this, choose a root coordinate nonzero at $f$. Such a coordinate exists since the right sides of any two distinct root equations are coprime. By the expansion above the weighted sums vanish also for the powers of this coordinate. Dividing by the corresponding power of its nonzero value leaves the moments of the scalars $\sigma(\xi^{-1})$. Sum these moment identities over $j$. Each nonidentity scalar contributes a zero geometric sum. The identity contributes $n c_1$, and $n$ is a unit by the primitive root hypothesis. The proof uses no restriction on the vanishing of the other root coordinates.
