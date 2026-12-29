# Ordered factorization from integral Chevalley root points

Fix a split pinning over a field $L$, a Chevalley model, an additive
valuation with values in $\mathbb R\cup\{\infty\}$, and a subgroup $U$ of
the rational points. `ContainsIntegralRoots` asks that $U$ contain each
Chevalley root point of parameter of nonnegative valuation, for every root.
Under this condition `ContainsIntegralRoots.ordered` factors every rational
point as a torus point, an ordered product of positive root points, and a
member of $U$. The positive system comes from any generic cocharacter, and
the enumeration of the indivisible positive roots can be chosen freely.

The argument adapts the rank one step in `IwasawaDecompositionReduction`.
Write $B$ for the minimal parabolic points. The relative Tits system reduces
$BU=G(L)$ to stability of $BU$ under lifts $n$ of simple reflections. The
simple root parabolic factorization separates off a point $x$ of the simple
root group. The other factor stays in $B$ upon conjugation by $n$.

If the parameter of $x$ is integral, choose $y$ in the same root group with
parameter $1$. Otherwise take $y=x$. In either case $y^{-1}x\in U$ and
the parameter of $y$ is nonzero with integral inverse. The Chevalley
opposite factor pair, transported through the pinned isomorphism, gives
an opposite root point $z\in U$ for which $m=zyz$ normalizes the torus.
Rank one factorization identifies its Weyl image with the simple
reflection. Thus $nm\in B$, and $nz^{-1}n^{-1}\in B$ since conjugation
takes the opposite root group to the positive one. The identity

$$
n x=(n z^{-1} n^{-1})(n m)(z^{-1} y^{-1} x)
$$

puts $nx$ in $BU$. This proves the stability and hence `parabolic_mul`.
Only the valuation inequality for a parameter or its inverse is needed.

Finally the limit under the generic cocharacter gives the centralizer
part of a point of $B$. The generic centralizer is the torus by maximality.
Removing that part leaves a point of the dynamic unipotent subgroup.
`RelativeRoot.dynamicRootOrderedProduct` supplies its root factors in the
prescribed order.
