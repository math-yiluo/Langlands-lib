# Weight coordinates on relative cochains

For a Lie algebra $L$, a Lie subalgebra $s$ and a representation $\pi$ on $V$,
`cochainWeightEquiv` writes $C^q(L,s;V)$ as a product of simultaneous
weight spaces of $V$. Given a basis of $\bigwedge^q(L/s)$ consisting of
weight vectors, there is one factor for each basis element, with the same
weight. This computes the relative cochain dimensions used in Euler
characteristics even when $V$ is infinite dimensional.

The construction is the infinitesimal analogue of the passage to the
tangent quotient in `RelativeCohomologyTangent`. Wedge the projections of a
tuple to $L/s$. Every relative cochain factors uniquely through this map.
For existence, precompose with a linear section of the quotient map and use
alternation and horizontality to recover the original cochain. Uniqueness
follows because pure wedges span. Acting by a member of $s$ on the wedge
replaces each argument in turn by its bracket with that member. Thus the
second relative condition is exactly equivariance of the resulting linear
map. Testing equivariance on a weight basis gives the product description.

For a finite ordered basis $(a_i)_{i\in I}$ of $L/s$ with weights $\alpha_i$,
`exterior_basis_weight` sums the weights in each basis wedge by the derivation
formula. When all coefficient weight spaces are finite dimensional,
`cochain_weight_formula` gives finite dimensionality and

$$\dim C^q(L,s;V)=\sum_{U\subseteq I,\ |U|=q}\dim V_{\sum_{i\in U}\alpha_i}.$$
