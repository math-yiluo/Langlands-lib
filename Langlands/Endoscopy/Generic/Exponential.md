# Separating the two variables in exponential polynomials

For the matrix Jordan decomposition, consider the complex linear space
of functions of a natural number $m$ and a complex number $t$ spanned
by

$$
a^m p(t), \qquad a\in\mathbb C,\qquad p\in\mathbb C[X].
$$

The functions with fixed base $a$ form the range of the linear map
`atom a`. Taking the supremum over all bases gives `functions`.
Multiplying two generators multiplies their bases and their polynomials,
so this space is closed under products by linearity in each variable.

The lemma `at_one` states that if $f(m,m)=0$ for all natural $m$, then
$f(1,t)=0$ for every complex $t$. Decompose $f$ as a finite sum grouped
by base. Let $S$ be the forward shift of a sequence and $\Delta$ the
forward difference on polynomial functions. Direct induction gives

$$
((S-a)^d(a^m p(m)))(n)=a^{n+d}(\Delta^d p)(n).
$$

The difference of order one greater than the polynomial degree vanishes.
Thus each diagonal summand belongs to the generalized eigenspace of $S$
with eigenvalue its base. Independence of those subspaces shows that
each summand vanishes on the diagonal. For $a\ne 0$, the polynomial
then has infinitely many roots and vanishes identically. The possible
base zero contributes zero at $m=1$ for all $t$.
