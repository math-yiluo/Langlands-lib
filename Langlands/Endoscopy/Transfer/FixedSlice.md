# One neighborhood for twisted semisimple descent

`Descent.FixedSliceStatement` concerns a connected reductive group $G$ over
a nonarchimedean local field $F$ of characteristic zero and an automorphism
$\theta$ of finite geometric outer order. Take $p\in G(F)$ with a
`SimultaneousTransfer.SemisimpleModel` for the twist. Write
$C=\{g\in G(F)\mid g^{-1}p\theta(g)=p\}$ and let $C^\circ(F)$ denote
the image of the rational points of the identity component of the represented
twisted centralizer.

There is an open neighborhood $U$ of the identity in $G(F)$, invariant
under ordinary conjugation by $C$, with both properties below.

1. For $z,w\in U\cap C$, if $g^{-1}zp\theta(g)=wp$, then $g\in C$.
2. For each subgroup $H$ containing $C^\circ(F)$ and each compact set
   $K\subseteq G(F)$, a single compact subset of $H\backslash G(F)$
   contains every coset $Hg$ such that $g^{-1}zp\theta(g)\in K$ for
   some $z\in U\cap C$.

In particular one can use either the neutral or the full rational
centralizer in the quotient. The conjugator conclusion itself concerns
the full rational centralizer.

This internal geometric lemma addresses two requirements of semisimple
descent, control of coincidences on a slice and compactness of the outer
integration region. It strengthens the identity case of
[`UniformOuterSupportStatement`](../Weighted/UniformOuterSupport.md) by
choosing $U$ before the compact set and controlling coincidences on that
same neighborhood. It does not assert openness of the slice map or
identify the full centralizer with its neutral component.
