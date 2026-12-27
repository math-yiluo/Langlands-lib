# Tempered induction columns on a family of packet occurrences

`StarPairColumnStatement` supplies the restriction of characters and multiplicity bounds used in the pair removal argument of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Theorem C.4.4(1) and §7.5. The statement allows a multiset of inserted labels, so the same argument works with one pair or with an empty set of insertions.

Fix table labels, a system of operators on presentations, an injective occurrence code, Jacquet operators and a base occurrence $\sigma$. `InFamily` requires the family of $\sigma$ and the same degree parity. The family spectrum keeps all ambient irreducible classes for its operator space.

For an induction count operator $A$ and a multiset $D$, a `StarPairColumn.Column` at a target key consists of a presentation with good tempered residual and target fibers, label agreement on the retained positions, and multiset $D$ of labels on the inserted positions. It specifies counts realized by the operators, including the agreement of pairings on the padded residual components. On each residual occurrence, each coefficient of $A$ is the number of summands at that class in the realized counts.

If the residual key is in the family, every residual column satisfies `PairRestriction` with extra multiset $D$ and each coefficient is at most one. If the target is in the family, every target occurrence has a residual occurrence in the family whose column contains it. Its parameter is the residual parameter plus $D$.
