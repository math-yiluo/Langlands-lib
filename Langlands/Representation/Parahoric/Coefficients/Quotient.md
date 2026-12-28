# Quotients by compatible open normal subgroups

For `I : Langlands.Parahoric.Iwahori G`, a `Level I` is an open normal
subgroup $K$ satisfying
$$K=(U\cap K)(L\cap K)(V\cap K).$$
This is the factorization in Dat, *Finitude pour les représentations lisses de
groupes p-adiques*, `dat-math-0607405-v1`, Définition 2.1(ii), p. 4.
The original product is bijective, so these coordinates are unique in $K$
as well. Every basis member gives a level by `I.level i`. Conversely
`Level.prepend` puts any such $K$ at the start of the basis, preserving all
three subgroups. The old sequence still refines every neighbourhood of $1$,
and the new term is itself a neighbourhood.

For `P : I.Level` and a topological group $G$, the quotient $G/K$ is
discrete. It is finite when $G$ is compact. `P.pair` uses the images of
$U,L,V$, with `P.levi` the image of $L$ under the quotient homomorphism.
Thus the middle group is realized inside $G/K$ and `P.hom.qL` sends $l$ to
its coset. `P.isProduct` applies `Iwahori.levelPair_isProduct` to the enlarged
basis at zero. `P.quotient` bundles this bijective multiplication with the
normalization laws and the constant trivial subgroup basis, giving an actual
Iwahori decomposition. This implements the quotient step in Dat, proof of
Proposition 2.2, p. 5, and the genuine case of Crisp–Meir–Onn, *A variant
of Harish-Chandra functors*, `crisp-meir-onn-1607-04486-v1`, Definition 2.1
and Observation 2.2(3), p. 6. This group argument uses no coefficient or
pro-$p$ hypothesis.

`P.hom` is the morphism of pairs from the original group. For $K\leq K'$
with corresponding levels `P`, `Q`, `P.transition Q h` is the morphism
from $G/K$ to $G/K'$, obtained from `Iwahori.changeHom` by adjoining both
levels to the basis. `transition_q` and `transition_qL` compute its two
components on representatives. The maps on groups are surjective.

The auxiliary `Pair.Hom.coordinates` uses uniqueness of target coordinates.
If $q(u\iota(l)v)=\iota'(t)$, then $q(u)=q(v)=1$ and $q_L(l)=t$.
For maps between products this proves both `surjective_qL` when $q$ is
surjective and `kernel_factors` by taking $t=1$. In particular the
factorization needed for inflation in Theorem 2.15(5) of Crisp–Meir–Onn,
p. 10, holds also for the transition between two compatible levels.
