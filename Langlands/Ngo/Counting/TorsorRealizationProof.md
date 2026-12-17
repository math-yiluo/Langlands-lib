# Effective descent of twisted points and their arrows

`Langlands.Ngo.Counting.torsorRealization` proves `TorsorRealizationStatement`,
the effective descent step in the quotient description of twisted points.
Let $k$ be finite, $G$ a commutative group scheme acting on $X$ over $k$,
and suppose both schemes are locally of finite type over $k$ and the
discrete geometric point module of $G$ is smooth. All torsors in the
construction are fppf sheaves.

## Objects

Given $m\in X(\bar k)$ and a continuous cocycle $z$ with
$z(g)\cdot g(m)=m$, choose a finite Galois extension on whose fixing
subgroup $z$ is trivial. The cocycle law implies that $z$ factors through
the finite Galois group and that the fixing subgroup fixes all values.
It fixes $m$ too. The module `TorsorRealization.Finite` descends these
points by factoring their residue field maps through the fixed field.

Over the resulting cover $U$, the finite values define a natural
cocycle $\xi$ by the decomposition of the double overlap into Galois
graphs (`TorsorRealization.Graphs`). If $p\in X(U)$ is the descended
point, the same graphs give $\xi(a,b)\cdot b^*p=a^*p$ for every pair of
lifts. The sheaf of local coordinates in `TorsorRealization.Families`
has transition rule $x_b=x_a\xi(a,b)$, so $x_a\cdot a^*p$ descends to
an equivariant map to $X$. The tautological section over $U$ has image
$p$ and differences $\xi$. In `TorsorRealization.Objects`,
`Realization.realize_geometric` pulls it back to $\bar k$ and verifies
that the image is $m$ and the twists are $z(g)$.

## Arrows

First suppose two geometric sections have equal images and twists.
`Realization.matching` in `TorsorRealization.Matching` uses
`torsorDescent` to put both sections over a common finite extension.
Equality of images descends by cancellation, and equality of twists
implies equality of the transition functions by checking Galois graphs.
`TorsorRealization.Arrows` glues the local map that keeps the coordinate
relative to the two sections. Its inverse is obtained by exchanging the
sections. The resulting quotient arrow is unique by local equivariance
and separation.

Finally, `Realization.labels` in `TorsorRealization.Labels` uses this
uniqueness with the target section translated by $h^{-1}$. The label
equations for $h$ say exactly that the translated section has the same
image and twists as the source. This gives a unique arrow $f$ with
$h\cdot f(x)=y$. Conversely the label of each arrow satisfies the two
equations by equivariance and naturality. The forward map of the
bijection has value `sectionLabel` as required.
