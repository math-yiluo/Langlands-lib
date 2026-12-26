# Closed groups acting by conjugation

Let $A$ be a finite dimensional algebra over a nonarchimedean local field
$F$, with a ring topology that is its $F$-module topology. Let $G$ be a
closed subgroup of the unit group $A^\times$ (with its usual topology, the
one induced by $u\mapsto(u,u^{-1})$) and let $V$ be an $F$-subspace of $A$
on which $G$ acts by conjugation, $g\cdot x=gxg^{-1}$. Assume that whenever
$G$ is locally compact and second countable with its Borel structure, and
the stabilizer of $0\in V$ is locally compact with its Borel structure,
every Haar measure on that stabilizer is right invariant.

Under these hypotheses `AdjointTopology.properties` proves:

- $G$ is locally compact and second countable;
- the subspace topology on $V$ is its $F$-module topology;
- the action $G\times V\to V$ is jointly continuous and commutes with
  multiplication by scalars in $F$;
- every Haar measure on $G$ for a Borel structure is right invariant.

## Proof

A finite dimensional module over $F$ is locally compact and second
countable. The units of $A$ form an open embedding into $A$
(`BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal`), so $A^\times$ is
locally compact; $G$ is closed in $A^\times$, hence locally compact, and it
embeds in $A$, hence is second countable. The module topology on $V$ comes
from `isModuleTopology_submodule`. Continuity of the action follows from
continuity of multiplication, of the inclusion of units and of inversion
in $G$, and conjugation is $F$-linear in $x$.

Every element of $G$ fixes $0$, so the stabilizer of $0$ is the top
subgroup of $G$. The private lemma `right` transfers right invariance from
the top subgroup to $G$: the map from $G$ to its top subgroup is an
isomorphism of topological groups, hence a measurable embedding. The
pushforward of a Haar measure $\mu$ on $G$ is a Haar measure on the top
subgroup, so it is right invariant by hypothesis. The isomorphism
intertwines right translations, and pushforward along a measurable
embedding is injective on measures, so $\mu$ itself is right invariant.
