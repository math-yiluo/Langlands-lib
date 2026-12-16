# Equivariance of the paired toral isomorphisms

The last step in [Ngô, *Le lemme fondamental pour les algèbres de Lie*](https://doi.org/10.1007/s10240-010-0026-7), Lemma 1.12.6, pp. 24–25, twists the split comparison by a common outer torsor. Compare [Halleck-Dubé, *The weighted fundamental lemma for non-split groups*](https://arxiv.org/abs/2611.26750v1), Proposition 17.5, p. 173. This module states the equivariance needed for gluing, before taking any twists.

Let $a,b$ be automorphisms of the two root data $A,B$. The hypothesis `CompatibleSquare` requires
$$
 a_X\psi^*=\psi^* b_X
$$
on rational characters, where $a_X,b_X$ are induced by the actions on integral characters. This holds in particular for a pair satisfying `ψ.ActsTogether a b`. Testing one pair at a time permits arbitrary common actions without conditions on the order of the acting group.

Work over a commutative ring $R$ in which the second lattice index $m_2$ is invertible. Fix a [comparison on functions](ToralComparison.md) $t$ from the toral algebra of $B$ to that of $A$, together with its restriction $c$ to Weyl invariants. Both statements use `IdentifiesLinear` and `RestrictsToInvariants` for these hypotheses.

* `ToralTransportComparisonStatement` asserts that $t$ intertwines `toralTransport` for $b$ and $a$, and $c$ intertwines `invariantTransport` in the same direction. The origin of the first identity is the displayed square on characters. Multiplying any character of $B$ by $m_2$ makes its pullback integral, so one can test the square there and cancel $m_2$. Restriction gives the second identity.
* `ToralEquivarianceStatement` expresses the two identities for [the isomorphisms of schemes](ToralSchemes.md) over $R$, with $R$ and the character lattices in the same universe. If $\tau,\nu$ are `cartanIso` and `characteristicIso`, then $\tau\circ a=b\circ\tau$ and $\nu\circ a=b\circ\nu$, using `toralSpaceTransport` and `toralBaseTransport` respectively. These [left actions](../ToralTransport.md) pull back functions by the inverse automorphisms. The square on rational characters also commutes for the inverses, so relative spectrum gives the stated direction.
