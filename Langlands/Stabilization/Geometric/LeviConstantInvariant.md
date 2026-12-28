# Conjugation invariance of the constant term pairing

Arthur, *A stable trace formula. I*, §1, pp. 16–18 and 22–23, uses
invariant distributions and defines induction by the pairing (1.7).
`LeviConstantInvariantStatement` gives a derived criterion for invariance
of this pairing on a component, using `ParabolicDistributionStatement`
and `LeviConstantSupportStatement` as hypotheses.

Fix integration data, a source component $i$, and the radical cells
hypothesis. Write $L$ and $G$ for the source and target height groups at
this component, $M$ for the Levi factor in $G$, and $\iota:L\to M$ for
`Integration.inclusion`. Let $S$ be a complex subspace of functions on
$L$ stable under conjugation by $L$, and let $d$ be a conjugation
invariant linear form on $S$.

Take a smooth test $f$ compact modulo the central torus. Write $F$ for
its restriction to the specified target component. Require that the
functions $x\mapsto F(k^{-1}xk)$ for $k$ in the full compact averaging
group $K$ span a finite dimensional space (`FiniteConjugates`). Require
also that every slice
$$
 x\longmapsto \delta(\iota x)^{1/2}\int_U F(k^{-1}(\iota x)uk)\,du
$$
belongs to $S$. Here $U$ is the radical and $\delta$ is the modulus of
the action of $M$ on $U$.

Then the constant term
$$
 C_i f(x)=\delta(\iota x)^{1/2}
    \int_U\int_K F(k^{-1}(\iota x)uk)\,dk\,du
$$
belongs to $S$. For any other test $f'$ satisfying the same hypotheses,
if $F'(x)=F(g^{-1}xg)$ on $G$ for some $g\in G$, then
$d(C_i f')=d(C_i f)$. The finite span permits averaging with an
algebraic linear form. No topology on $S$ or continuity of $d$ is
required. The choice of $S$ and the membership of the individual slices
are separate from this criterion.
