# Compact multiplicities and relative Lie algebra cohomology

Suppose a complex Lie algebra $L$ and a group $K$ act on $M$ by commuting
actions $\pi$ and $\sigma$. Let $E$ carry a representation $\tau$ of $K$.
`MultiplicityData` models the space $N=\operatorname{Hom}_K(E,M)$ with its
induced $L$-action $\nu$. It allows a separate realization of $N$ by specifying
bilinear evaluation, equivariance for both actions, separation by evaluations
and representability of all intertwiners.

For $L$ finite dimensional, $K$ compact and $\sigma$ the group action of a
Harish-Chandra pair module, `MultiplicityData.equiv` gives a linear equivalence
for any Lie subalgebra $s$ and degree $q$,

$$H^q(L,s;N)\simeq\operatorname{Hom}_K(E,H^q(L,s;M)).$$

This is the formal exactness argument needed to compute compact multiplicities
in the relative cohomology construction. `realize_cochains` represents a
linear equivariant family of relative cochains by applying representability
at each tuple in $L$. Separation proves alternation and the two relative
conditions. Evaluation commutes with the differential, so evaluating a cocycle
and taking classes defines `toIntertwiner`.

For surjectivity, `lift_classes` gives an equivariant family of representatives.
Realize these as a single cochain, which is closed since all its evaluations
are closed. An element of the kernel evaluates into coboundaries. In degree
zero separation forces it to vanish. In positive degrees `lift_boundaries`
gives a family of primitives, which `realize_cochains` turns into a single
primitive. Conversely every boundary maps to zero by `onCocycles_mem`. The
linear isomorphism theorem now gives the equivalence.
