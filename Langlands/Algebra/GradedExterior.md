# Exterior presentation from the grading and the group law

`Langlands.Algebra.GradedExteriorStatement` is an algebraic criterion
motivated by Ngô, *Le lemme fondamental pour les algèbres de Lie*, §7.4.3
(p. 118) and Proposition 7.5.1 (p. 122). The intended application concerns
ordinary cup cohomology of an abelian variety and its square. The criterion
concerns the cohomology algebra, leaving the identification of its dual
with the homology algebra and the action on another scheme separate.

Let $F$ be a field of characteristic zero. Let $A,S$ be $\mathbb Z$-graded
$F$-algebras with components $H_i,J_i$, respectively. Suppose $A$ is
finite dimensional and supported in $[0,2n]$ with $n\ge 0$. An augmentation
$\varepsilon:A\to F$ gives projection to degree zero followed by the
identification with scalars, in the precise sense that
$\operatorname{pr}_0(x)=\varepsilon(x)1_A$. Suppose $S$ is graded
commutative. Three algebra maps $p,q,\Delta:A\to S$ preserve degree.
Ordered products $p(x)q(y)$ give a linear isomorphism $A\otimes_F A\to S$.
Two linear maps $e,r:S\to A$ satisfy
$$
e(p(x)q(y))=\varepsilon(x)y,\qquad r(p(x)q(y))=\varepsilon(y)x,
\qquad e\Delta=r\Delta=\operatorname{id}_A.
$$
For cohomology the three maps to $S$ correspond to pullbacks along the two
projections and multiplication. The restrictions along the two axes give
$e$ and $r$.

Suppose there is $L\in H_2$ with $L^n\ne 0$. The conclusions are
$\Delta x=p(x)+q(x)$ for all $x\in H_1$, $\dim_F H_1=2n$, and an
algebra isomorphism $\bigwedge_F H_1\simeq A$ taking each generator to its
underlying element. This derives the dimension together with the algebra
presentation. The nonzero power and the support bounds are hypotheses.
