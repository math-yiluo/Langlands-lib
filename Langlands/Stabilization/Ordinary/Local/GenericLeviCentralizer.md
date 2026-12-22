# The centralizer of a generic central translate

`Langlands.Stabilization.Ordinary.Local.GenericLeviCentralizerStatement`
concerns an affine group scheme $G$ locally of finite type over a field $k$.
Let $\chi:\mathbb G_m\to G$ be a cocharacter, $M=Z_G(\chi)$ its dynamic
centralizer, and $x\in M(k)$. For all but finitely many $t\in k^\times$,

\[
 Z_G(\chi(t)x)=M\cap Z_G(x).
\]

The parameter is a rational point of $\mathbb G_m$. The equality compares
subgroup functors on every test scheme over $k$, so it includes the full
centralizers. The exclusion may depend on $x$ and $\chi$ but is uniform in
the test scheme. Over a finite field the assertion may be vacuous.

## Role and origin

Arthur, *A stable trace formula III*, §3, pp. 31–38, uses germs tested on
ambient-regular classes to compare singular evaluations. This statement
isolates an algebraic step in applying `CentralApproach` to that problem.
When $M$ is a Levi defined by $\chi$, the right side is the centralizer in
$M$ of $x$, viewed in $G$. If that centralizer is a torus, the generic
translate therefore has toral full centralizer in $G$. Semisimplicity,
topological approximation and detection of orbital germs are separate issues.

The finite exclusion is a derived linear algebra assertion. In a faithful
representation with $\chi$ diagonal, an entry between distinct weights can
survive only when a nonzero power of $t$ occurs in the spectrum of conjugation
by $x$. This is the weight argument of
`Langlands.Endoscopy.SimultaneousTransfer.LeviSeparation` specialized to
ordinary conjugation and applied over arbitrary coefficient algebras by
separating their elements with linear forms. No local transfer identity
enters the statement.
