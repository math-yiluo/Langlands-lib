# Small étale neighborhoods and least labels

`Langlands.AlgebraicGeometry.etaleStratumNeighborhood` proves
[`EtaleStratumNeighborhoodStatement`](EtaleStratumNeighborhood.md).
Write $s$ for the stratum index on $X$, $F$ for the monotone map to the
partially ordered set $I$, and $f=F\circ s$ for the label. For an étale
object $p:U\to X$, a fibre means a fibre of $f\circ p$ on $U$.

## Two consequences of the frontier order

The proof uses two results from
[`FrontierStratificationProof`](../Topology/FrontierStratificationProof.md).

* `isOpen_locus` applies `isClosed_preimage_iff` to the complement of an
  upper set of indices. The union of the strata in the upper set is open.
* `closed_fibre` uses `monotone_loci` to see that $\{x\mid f(x)\le i\}$
  is closed. If $i$ is minimal among the labels occurring on $U$, its
  fibre equals the inverse image of this sublevel set under $p$, hence
  is closed.

## A neighborhood at a given point

For $y\in U$, put $a=s(p(y))$. In `neighborhood` take the open subscheme
$$
V=\{z\in U\mid a\le s(p(z))\}.
$$
It contains $y$ and its inclusion into $U$ gives a morphism of étale
objects. The label $F(a)$ is least on $V$ by monotonicity, so its fibre
is nonempty and closed.

For uniqueness, `small_of_le` uses the original index $a$ before applying
$F$. Write $q:V\to X$ for the structure map. If a closed fibre of label
$j$ contains $z$, let $B$ be the stratum of $q(z)$. The frontier condition
and $a\le s(q(z))$ give $q(y)\in\overline B$. Since $q$ is étale, it is
open. Thus
$$
y\in q^{-1}(\overline B)\subseteq \overline{q^{-1}(B)}.
$$
The closed fibre of $j$ contains $q^{-1}(B)$ and hence contains $y$.
Consequently $j=F(a)$. This works even if several strata have label $j$.

## Least labels, restriction and relations

For an arbitrary small object of type $i$, `type_le` uses that the range of
$f\circ p$ lies in the finite range of $F$. Given any occurring label,
`Set.Finite.exists_le_minimal` supplies a minimal occurring label below it.
The latter has nonempty closed fibre, so it equals $i$ by `SmallOfType`.
Along a morphism from a small object of type $j$ to one of type $i$, a
point of label $j$ maps to a point of the same label. This gives $i\le j$.

For a monotone family of subgroups $N$, membership of $m$ in $N_{F(a)}$
is an upper condition on $a$. Applying `isOpen_locus` gives `OpenRelations`.
On an object of type $i$, every subgroup in the intersection `common`
contains $N_i$, and a point of label $i$ contributes $N_i$ itself. Thus
`common` equals $N_i$.

This is the order argument behind Ngô, *Le lemme fondamental pour les
algèbres de Lie*, §5.5.2, pp. 98–99 (`ngo-2010-fundamental-lemma-published`,
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
The general labels take the place of the inertia and monodromy pairs.
The intersection calculation concerns the relations used by the
[presheaf of quotients](EtaleRelationQuotient.md) before sheafification.
