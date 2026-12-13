# Local to global descent for powers of regular elliptic matrices

Let $K$ be a number field containing a primitive $n$-th root of unity, with
$n>0$. Suppose $g\in\mathrm{GL}_r(K)$ is regular elliptic. If $g$ becomes
an $n$-th power over all but finitely many finite completions, then $g$ is
an $n$-th power over $K$. This is `exists_gl_pow_of_eventually_gl_pow`.
It provides a way to descend the power part of a rational regular elliptic
class after any scalar factor has been removed.

## Proof

Write $P$ for the characteristic polynomial. For a regular semisimple matrix
there is a cyclic vector by `BaseChange.regularCyclicBasis`. Evaluation of
$K[X]/(P)$ at the matrix is therefore injective, and every invertible
commuting matrix comes from a unit, as in `RegularNormCentralizerAlgebra`.
Any matrix root commutes with the matrix, so it yields an $n$-th root of
the class of $X$ in this algebra. Applying this with exponent one defines
`charpolyRootUnit`, the invertible class of $X$.

In the elliptic case $L=K[X]/(P)$ is a number field. For a finite place $w$
of $L$ above $v$ of $K$, the characteristic polynomial algebra of the
matrix over $K_v$ maps to $L_w$ by sending the variable to the image of the
class of $X$. This takes any local root just constructed to a root in $L_w$.
By `Global.AdelicFunctoriality.tendsto_under_cofinite` only finitely many
places of $L$ are excluded. The primitive root remains primitive in $L$,
so `Global.Arithmetic.LocalGlobalUnitPowers.exists_pow_eq_of_eventually_pow`
gives a root in $L^\times$. Evaluation at $g$ gives the required matrix.
