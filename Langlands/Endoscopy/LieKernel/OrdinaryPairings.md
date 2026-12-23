# Invariant pairings for ordinary endoscopy

Use the [ordinary endoscopic context](../LieTrace/OrdinaryGeometry.md) for three connected reductive groups over a nonarchimedean local field of characteristic zero. Here $G$ is the inner form, $S$ the quasi-split group and $H$ its endoscopic group.

`OrdinaryPairingsStatement` asserts that $\mathfrak g(F)$ admits an invariant, nondegenerate symmetric bilinear form. For every such form $B$ there are forms $D,E$ of the same kind on $\mathfrak s(F),\mathfrak h(F)$, respectively, satisfying two simultaneous conditions.

* For any two regular torus charts for $G,S$ and any rational torus isomorphism given geometrically by the inner twist followed by conjugation as in `InnerAt`, the induced Cartan map is an isometry from $B$ to $D$.
* For every `ImageAt` from $H$ to $S$, including images outside the range of $G$, the induced Cartan map is an isometry from $E$ to $D$.

In both cases the statement includes existence of a linear equivalence between rational Cartans satisfying `RegularChart.Induces`. This condition identifies its action on the whole Cartan with the differential of the specified torus isomorphism. The forms are chosen before the charts.

J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (1995), VIII.6, pp. 88–89 transports a given form through the inner twist and then uses the correspondence of pinned tori and invariant extension to obtain the endoscopic form. See also *Le lemme fondamental implique le transfert* (1997), §1.1, pp. 153–154 and §2.5, p. 162. The nonemptiness clause makes the initial choice explicit. It is a separate existence assertion implicit in fixing a pairing, for example via the trace form of a faithful representation in characteristic zero. The isometries are the pairing part of the [compatible kernel construction](OrdinaryExistence.md).
