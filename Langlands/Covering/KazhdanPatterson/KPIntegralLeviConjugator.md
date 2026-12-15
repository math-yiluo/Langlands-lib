# Simultaneous integral block diagonalization with determinant in the unit group

Let $F$ be a field with a valuation relation and $\gamma\in GL_r(F)$ regular
semisimple of positive rank and nonelliptic. `KPIntegralLeviConjugator`
asserts that there is a standard block shape with all block sizes less than
$r$, and a single $t\in GL_r(F)$ with determinant a valuation unit, such that
for every $y\in GL_r(\mathcal O_F)$ commuting with $\gamma$, the matrix
$tyt^{-1}$ is block diagonal with blocks invertible over $\mathcal O_F$.
The determinant condition allows this change of basis under an unramified
determinant character.

## Proof

The result follows from regular semisimple Levi decomposition and parabolic
Iwasawa factorization. `kpIntegralLeviConjugator` first chooses $x$ carrying
$\gamma$ by conjugation into a proper two-block Levi $M$. Regularity puts the
entire conjugated centralizer inside $M$.

For this fixed $x$, `adjust_basis` writes $x=pk$ with $p$ in the standard
parabolic and $k$ integral invertible. Let $l$ be the embedded Levi projection
of $p$. Then $t=l^{-1}x$ has determinant $\det k$, since the determinant of
$p$ is the product of those of its diagonal blocks. If $a=xyx^{-1}$ lies in
$M$, then $p^{-1}ap=kyk^{-1}$ is an integral invertible parabolic element.
Its Levi projection has integral invertible blocks, and its image in the
ambient group is $l^{-1}al=tyt^{-1}$. This proves the assertion simultaneously
for all the indicated $y$.
