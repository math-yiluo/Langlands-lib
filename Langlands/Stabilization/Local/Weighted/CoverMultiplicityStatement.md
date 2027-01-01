# Counting rational orbits over a single class

`CoverMultiplicityLaws` isolates the double class calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.3.5, pp. 351–352. Work with the untwisted groups of a `CentralCoverChart`, the trivial character and normal full image $N=Z(F)q(G_\star(F))$. The count $c_T$ is `doubleCount T`, the cardinality of $(TN)\backslash G(F)$. Coherent neutral measures supply the conjugacy of the neutral centralizers, so the first assertion says that this count is constant on a rational orbit.

For the other assertions take a regular point $p$ whose neutral centralizer $T$ contains the central factor and equals the full rational centralizer. Suppose that the star chart is invariant under rational conjugation and that regular lifts $b(u)$ in it satisfy

$$zq(b(u))=u^{-1}pu\qquad(u\in G(F)).$$

Here $z$ is fixed. Then $b(u)$ and $b(v)$ are rationally conjugate exactly when $u,v$ give the same class modulo $TN$. For a finite set $A$ of pairwise rationally inequivalent regular points in the star chart meeting all the orbits of the $b(u)$, `above z p A` selects those $a\in A$ for which $zq(a)$ is rationally conjugate to $p$ (`liesOver`). It has cardinality $c_T$. For any rationally invariant complex function $H$ of a regular star point and a transversal $U$ for $N\backslash G(F)$ the statement also gives

$$\sum_{a\in\operatorname{above}(z,p,A)}H(a)=\frac{c_T}{|U|}\sum_{u\in U}H(b(u)).$$

Indeed, each double class occurs $|U|/c_T$ times among the representatives. This form of the count accommodates both the normalized forward formula and the repeated lifts of the reverse formula in III.3.1. The existence of regular lifts and the identification of full and neutral centralizers are hypotheses. Stable class geometry enters when taking $A$ to be a transversal of a stable class.
