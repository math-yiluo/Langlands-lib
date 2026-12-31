# Finite orbits on the central cocharacters of a Levi

Let $P$ be a rational parabolic with Levi $M$ in a connected reductive group
$G$ over a field $F$. Write $m$ for the inclusion of $M$ in $G$. For an
$F$-automorphism $θ$ of $G$, `Generation.Transport A θ β` means that $β$ on
$M$ is induced by $\operatorname{Int}(g)$ or $\operatorname{Int}(g)θ$ for
some $g\in G(F)$. The inducing automorphism preserves $M$ and may move $P$.
Both choices enter when comparing the ordinary stabilizer and the twisted
transporters of an inducing representation in `Generation.PrimitiveFiniteness`.

`finiteTransport` gives a finite set containing any given central map
$χ:C\to M$ and stable under all these transports when $θ$ has finite
geometric outer order. All members are central maps. The case $C=\mathbb G_m$
gives the cocharacter orbits. This is an internal extension of the argument
for `MW.LeviSpace.weyl_finite` to a Levi that need not have a twisted
parabolic origin.

## Proof

Fix a geometric automorphism $e$ of $G$ over the algebraic closure. Consider
all $F$-automorphisms $d$ preserving $M$ that become $e\circ\operatorname{Int}(s)$
for some geometric point $s$. The set `layer A χ e` consists of their
translates of $χ$. If two such automorphisms $d,d'$ send $P$ to the same
subgroup, then $d'^{-1}d$ preserves $P$ and $M$ and becomes inner over the
algebraic closure. Its conjugating element normalizes both subgroups there
by the restriction squares. The joint normalizer is $M$ by
`MW.ParabolicPair.joint_iff` and base change of normalizers. Consequently
the restriction to $M$ is geometrically inner and fixes $χ$, as can be
checked after the faithful base change. Thus the two translates agree.
As every image of $P$ has the given Levi, `leviParabolicFinite` now gives
finiteness of the layer.

Choose $N>0$ such that $θ^N$ is geometrically inner. Take the union of
the layers for $e=θ^r$ over $0\le r<N$ after base change. The identity
places $χ$ in this set. Postcomposition by an inner automorphism preserves
each layer since conjugation by an automorphism carries inner automorphisms
to inner automorphisms. Postcomposition by $\operatorname{Int}(g)θ$ takes
the layer for $r$ into that for $r+1$, using the expression of $θ^N$ as
an inner automorphism at the last step to return to the layer of the identity.
