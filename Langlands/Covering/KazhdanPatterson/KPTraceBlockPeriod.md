# Local block averages and lifted standard radical integrals

Let $C$ be a finite central cover of the adelic general linear group, equipped
with a compatible family of lifts of the standard radicals. Fix one finite
place $v$. The condition `HasZeroBlockIntegrals` on $f:C\to\mathbb C$ requires
that for every decomposition $n=a+b$ into positive integers, every continuous
homomorphic lift $L$ of the upper two-block unipotent group supported at $v$,
every additive Haar measure on the matrix space and every $x,y\in C$,
$$
\int_{M_{a,b}(F_v)} f(x L(Z)y)\,dZ=0.
$$

For continuous compactly supported $f$,
`hasZeroRadicalIntegrals_of_block` deduces `HasZeroRadicalIntegrals` from this
condition. The argument adapts `generalLinearRadicalIntegralVanishing` to a
cover. The standard parabolic order shows that each strict index gives a
proper parabolic. The geometric radical of this parabolic has standard image
by `range_radical_eq_standardUnipotent`. Its description by weights gives a
threshold and a permutation yielding a conjugate of a two-block group in
the radical. The resulting local inclusion $i$ has closed image and is a
topological embedding.

Choose a lift $z$ of the conjugator that takes this subgroup back to the
upper two-block group. If $j$ denotes the chosen radical lift, then
$L(Z)=zj(i(Z))z^{-1}$ satisfies the projection condition. For any radical
element $t$, use the translates $xz^{-1}$ and $zj(t)y$ to obtain zero
average of $f(xj(i(Z)t)y)$. The function on the radical is continuous and
compactly supported by `isClosedEmbedding_lift`. The Weil integration
formula for the closed additive subgroup now gives a zero integral over
the radical, which is unimodular by compactness of its rational quotient.
Haar uniqueness gives the same conclusion for any Haar normalization.
