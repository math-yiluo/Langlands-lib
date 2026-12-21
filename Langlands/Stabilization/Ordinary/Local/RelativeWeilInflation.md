# Detecting inflation on the relative Weil group

In the proof of Lemma 8.1 in Arthur, *A stable trace formula III*, §8,
pp. 120–121, the restriction test after (8.5)–(8.6) identifies a kernel
with the classes inflated from the splitting field. The argument on
p. 127 for Lemma 8.2 uses a related implication for an additional
splitting extension. `RelativeWeilInflationStatement` is the version
at the relative Weil group of a finite Galois extension $E/F$.

Write $C_E$ for the idèle class group and $\pi:W_{E/F}\to\mathrm{Gal}(E/F)$
for the projection of the class extension with kernel $C_E$. The class
family is a parameter. For every finite $v$ and every $w\mid v$, the
statement takes a local map $\iota_{v,w}:W_{F_v}\to W_{E/F}$ satisfying
`RelativeWeilGroup.IsLocalRelativeWeilMap` with a specified geometric
reciprocity candidate for $E_w$. In particular, on $W_{E_w}$ this uses
the inverse of the image of the reciprocity unit in $C_E$.

Let $A$ be a Hausdorff commutative topological group isomorphic as a
topological group to a product of copies of $\mathbb C^\times$, with
Weil action through $\pi$. This includes the complex dual of a torus
split by $E$. Let $z$ be a continuous cocycle with values in $A$. Local
neutrality at $v$ means that for each $w\mid v$ the composite with
$\iota_{v,w}$ is a coboundary. The statements are as follows.

* If local neutrality holds at the places below all but finitely many
  places of $E$ of prime absolute norm, then $z$ descends.
* For any finite set $V$ of finite places of $F$, local neutrality at
  all completely split finite places outside $V$ is equivalent to descent.

Descent means that $z=d\circ\pi$ for a unique cocycle $d$, with neutrality
of the two classes equivalent. The reason for testing degree-one places is
that the coordinates of $z$ on $C_E$ are Hecke characters, so
`DegreeOneHeckeStatement` can be applied to them. The formulation concerns
relative Weil groups with the indicated local maps. It does not assert
existence of the maps or factorization through a relative group for a
cocycle of the absolute global Weil group.
