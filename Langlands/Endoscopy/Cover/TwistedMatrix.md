# The embedding for a covered ambient group

`TwistedMatrixStatement` expresses Kaletha, arXiv:2209.14357v2, §3.2,
p. 52, (3.2.1), in the matrix model of (3.1.4). It works with individual
pairs and normalized lifts as in (2.6.2), pp. 32–33. It gives the maps
at all lifts together with their comparison squares.

## Common torus and the two actions

Write $Y$ for the common lattice and $\rho,\rho'$ for the ambient and
subgroup actions. Assume both actions are locally constant and use the
sequences

$$V\xrightarrow f Y\xrightarrow g M\to0,\qquad
W\xrightarrow b Y\xrightarrow h N\to0$$

exact at $Y$ and at the last term, with $f$ injective. Here $W$ denotes
a lattice. The parameter group is $\Gamma$. Let `B.group` be the ordinary
matrix subgroup inside $L$. Take an ambient `DualExtension` on the matrix
row with centre realized through $g$ and the injective common torus map
$j$. Assume the subgroup section $m$ acts on this torus through $\rho'$.
For a sign pair $a$ use `HasLabelLMap` from the untwisted construction
with root maps $U$ and permutation $\pi$.

The result supplies an ordinary subgroup extension $A$ on a semidirect
product, the central twist laws on both sides and a map $i:N\to M$
satisfying $ih=g$. Its action on the subgroup side comes from the
corrected sections for every lift of $a$. They act by $\rho'$ on the
torus and permute the specified root maps with multiplier one. The centre
of $A$ is realized through $h$.

## Product and image

One continuous homomorphism $R$ transports pairs by `TransportsPairs`.
For any $n>0$ and ambient pair $p$ killed by $n$, the pair $aR(p)$ is
killed by $\operatorname{lcm}(n,2)$. Evaluation gives the sign times the
ambient character pulled back by the dual of $R$. These are full pairs
of the kind used in `HasFiniteLabels`.

Both adjoint cochains admit lifts. For any lifts $x,l$ of $a,p$ the
central factors $t,z$ exist uniquely. Then $xl$ lifts the product and
its central factor is $r=t\,i^*z$. The unique continuous homomorphism
specified by `IsTwistedMatrixMap` from the twist of $A$ by $r$ to the
ambient twist by $z$ has matrix coordinates

$$(d,w)\longmapsto (d\,j(x(w))^{-1}m(w),w).$$

It is a topological embedding over $\Gamma$ and restricts to the given
dual inclusion. A point of the ambient twist belongs to its image exactly
when its underlying matrix pair lies in `B.group`. This describes the
twisted subgroup using the ordinary subgroup coordinates of §3.2.

For a second pair of lifts $x',l'$ of the same two labels,
`TwistedMatrixChange` gives continuous transition cochains $c,d$ with
torus coordinates $x^{-1}x',l^{-1}l'$. The source comparison uses
$c\,i^*d$ and the target comparison uses $d$. Both are topological group
isomorphisms and the square of embeddings commutes.
