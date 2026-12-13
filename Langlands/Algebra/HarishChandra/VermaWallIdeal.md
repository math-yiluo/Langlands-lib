# A mirror Verma quotient across one wall

Let $I$ be a two-sided ideal in the complex enveloping algebra, and write $R_X(ν)$ for the mirror Verma right ideal with positive roots determined by $X$. Suppose $1$ survives modulo $K=I+R_X(ν)$. For a wall crossing from $X$ to $X'$ at the root $α$, let $e,f,h$ be the corresponding normalized triple. If $ν(h)$ is outside the nonpositive integers, `WallCrossing.one_not_mem_sup_vermaIdeal` shows that $1$ also survives modulo $I+R_{X'}(ν-α)$. This is an algebraic step for following a regular parameter in Jacquet translation. It extends the single-wall calculation in `VermaWallCrossing` by allowing an arbitrary two-sided ideal.

The proof uses the right ideal of elements $z$ satisfying
$$
z f^n = f(u + v f^n),\qquad u\in K
$$
for some natural $n$ and enveloping element $v$. The adjoint action of $f$ is locally nilpotent on the enveloping algebra by the product rule. Commuting $f$ past a factor repeatedly therefore clears denominators. In particular for each $b$ one has $b f^r = f^n w$ for suitable $r,w$, proving right stability. Applied to $I$ and to the common positive roots, which are stable under this adjoint action, the same computation gives membership in the displayed ideal. It also contains $f$ and the new Cartan relations by direct commutation.

If $1$ belongs to that ideal, one obtains $f^m-v f^{m+1}\in K$. For this cancellation one can multiply by extra powers on the right, since $f w=0$ implies $w f^k=0$ for large $k$ by adjoint local nilpotence. Replace $v$ by its negative-letter PBW projection. The terms of $v f^{m+1}$ now have real grades strictly below the grade of $f^m$ for the adjoint action of $X$. The space $K$ is stable under that action, so separating a finite sum of eigenvectors gives $f^m\in K$. The rank-one commutation formula with $e$ lowers the exponent successively, with nonzero coefficients by the condition on $ν(h)$. This would put $1$ in $K$.
