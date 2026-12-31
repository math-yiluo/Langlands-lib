# A cocharacter of the specified maximal torus

In Arthur, *A stable trace formula III*, §7, (7.4) on p. 98 and the proof of Lemma 7.2 on pp. 100–101, one needs to compare Levi subgroups along with the ambient groups and tori. `TorusLeviPresentationStatement` isolates a group-theoretic step over a common field. This formulation is derived from the cocharacter description of parabolics and Levi subgroups.

Let $G$ be connected reductive over a field $F$, $P$ a parabolic subgroup, $M$ a rational Levi subgroup of $P$, and $i:T\to G$ a maximal torus with a specified factorization through $M$. There is an $F$-cocharacter $\nu$ of $T$ such that $P$ is the dynamic parabolic of $i\circ\nu$ and $M$ its centralizer in $G$. For **every** maximal embedding $j:T\to H$ in another connected reductive group over $F$, the same $\nu$ gives a parabolic $Q$ and a rational Levi $N$ of $Q$ in $H$, with a maximal embedding $T\to N$ inducing $j$.

`PresentsTorusLevi` records the factorization and the two representations of subgroup functors over a general base scheme. The idea over a field is that any cocharacter defining the given pair centralizes the maximal torus contained in its Levi, hence factors through that torus. The statement concerns existence and does not assert ellipticity, properness, or an isomorphism between the two groups.
