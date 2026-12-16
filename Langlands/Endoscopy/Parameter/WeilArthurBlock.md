# Tensor blocks over irreducible Weil representations

In [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3),
§4.1 and Corollary 4.4.5, the sign involves the constituents of the simultaneous
norm diagonal, and the formula on a generator uses the Weil class underlying
a block of length $n$. `WeilArthurBlock F E m n` stores an L-parameter of
rank $m$, an Arthur parameter of rank $mn$, and the tensor formula for the
second in terms of the first and $\operatorname{Sym}^{n-1}$. It requires
irreducibility of the first representation **on the Weil group** after
restriction to the norm graph. This is the condition needed for a single
string of weights. The construction assumes these parameters and the
tensor realization.

`weil` is the first continuous representation on that graph and `base` is
its irreducible class. In `weilConstituents_irreducible` the coefficients of
an irreducible object are those of its basis vector, so the multiplicities
give a singleton multiset. Applying `diagonalWeil_tensor` gives in `weights`
one twist of `base` by each exponent $(n-1-2j)/2$ for $0\le j<n$.

For a quadratic extension with a fixed Weil lift, `base_selfDual` deduces
conjugate self-duality from a nondegenerate invariant pairing on the first
representation. In this case `weights_selfDual` gives the classes of the
reversal string. More generally `base_dual` takes a genuine equivalence
of one first representation with the conjugate dual of another. In
`weights_dual` the conjugate-dual operation on the full multiset replaces
the base by its conjugate dual and negates the exponents. Reindexing by
$j\mapsto n-1-j$ recovers the multiset of the partner of equal length.
