# Covering full trace fibers by products of Jordan components

Fix a component of the ordinary test datum at a finite place. Let $\pi$ be the simultaneous traces of any family of algebraic matrix representations and let $D$ be a finite set of trace values. Write $Z$ for the image of the specified central homomorphism.

* `CoversSemisimpleTraces` requires that every semisimple point over $t\in D$ be conjugate, up to translation by $Z$, to some semisimple element of a finite list $S(t)$.
* `CoversCentralizerUnipotents` requires that for each such semisimple list element $a$, every unipotent point commuting with $a$ be conjugate to some element of a finite list $U(a)$ under the rational centralizer of $a$.

`TraceJordanCoverStatement` asserts that the entire preimage of $D$ is covered by the orbits of a finite set $R$ under rational conjugacy and translation by $Z$, with
$$
 |R| \leq \sum_{t\in D} \sum_{a\in S(t)} |U(a)|.
$$
The lists may contain unused entries. Only coverage is asserted, so the representations need not kill $Z$ here. That additional condition ensures invariance of the fibers when applying the result to orbital germs.

This is a consequence of rational Jordan decomposition and the semisimple invariance of trace in `OrbitalTraceParameterStatement`. It isolates the class counting used to bound spaces of geometric distributions as in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.5.1(1), pp. 119–120, for the ordinary germ term in Arthur, *A stable trace formula III*, §3, (3.3)–(3.4). Existence of the two finite covers is a separate geometric hypothesis.
