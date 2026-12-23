# The local fundamental class in common coordinates

`Langlands.Stabilization.Ordinary.Local.LocalTateTransportStatement` is a
change of coordinates for the arithmetic of Arthur, *A stable trace formula
III*, §8, pp. 121–122. There the Galois group at a distinguished place is
identified with the global Galois group. The norm comparison for that place
uses a class satisfying the hypotheses of Tate–Nakayama in the common group.

Let $K$ be a finite extension of $\mathbb Q_p$ and $L/K$ finite Galois.
Take a family of invariant maps satisfying
`Langlands.ClassFieldTheory.Local.InvariantFamily.RelativeClassFormation`.
Let $d:\operatorname{Gal}(L/K)\to G$ be a bijective homomorphism of finite
groups, and let $M$ be an integral $G$-module with an isomorphism
$q:d^*M\simeq L^\times$ of local Galois modules. Write the coefficients
additively. All integer scalars are lifted to the carrier universe.

There is a unique $a\in H^2(G,M)$ whose image under restriction along $d$
and application of $q$ has local invariant $1/[L:K]$ modulo $\mathbb Z$.
Every such $a$ satisfies `Langlands.Tate.IsTateClass`. Explicitly,
for every subgroup $S\le G$, the group $H^1(S,M)$ vanishes and the
restriction of $a$ generates $H^2(S,M)$ with exact order $|S|$.

The subgroup assertion comes from the local class formation for the
intermediate field fixed by $d^{-1}(S)$ and naturality of restriction.
The statement treats one identification at a time. Identifying the classes
chosen by different local invariant maps requires compatibility of the
local data.
