# Matrix coefficients of separated adelic tests

`PureFactorsStatement` is an internal measure and representation step for products of local tests in the discrete comparisons of Arthur (Theorem 1.5.2, (1.5.3)–(1.5.5), pp. 45–46) and Mok (Theorem 2.5.2, (2.5.1)–(2.5.8), pp. 34–35).

Fix a number field and an affine group scheme locally of finite type over it. Let `N` be `AdelicHaarFactors` for subgroups $U_i$ with initial exceptional set $S$. Write $c$ for `N.scalar`, the ratio of ambient Haar to the product of the displayed local measures and normalized tail Haar. `SeparatedTest N T f u` requires $u_i=1_{U_i}$ off the finite set $T$ and
$$
c f(g) = \left(\prod_{i\in T}u_i(g_i)\right) 1_{\{g_j\in U_j\;\forall j\notin T\}}.
$$
Thus one can absorb the Haar scalar into a displayed local test. The statement requires no equality between $S$ and $T$.

Let $R$ be a Hilbert restricted product of `UnitaryFactors` whose actions are pulled back from the local representations $\rho_i$ by the place maps. At all but finitely many places assume that $U_i$ fixes the reference vector. `Integrates` requires integrability on each vector and equality of the operator on that vector with the strong integral of the test times the action. Suppose $B$ integrates $f$ for ambient Haar and $L_i$ integrates $u_i$ for the given local measure. Then `R.Factors B L` holds. For every pair of elementary vectors, one can compute the coefficient of $B$ as a finite product of the corresponding local coefficients over an arbitrarily enlarged finite set containing their deviations from the reference vectors. This supplies the coefficient hypothesis of `ProductTraceStatement`. It treats separated tests and makes no assertion that every joint archimedean test is separated.
