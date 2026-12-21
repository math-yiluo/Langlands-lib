# Finitely many nonzero character values on periodic cosets

For an open subgroup $K$, `HasKPCosetPeriod K g z n` means that
$g^{-1}Kg\subseteq K$ and $g^n\in zK$. This describes elements that act
periodically up to a scalar on fixed vectors when $z$ acts by a scalar.
The condition does not require a choice of representation.

`HasKPCosetPeriod.finite` applies when $K$ is compact, $n>0$ and the
representations $\pi_i$ are admissible over the complex numbers. Suppose
$z$ acts by the same nonzero scalar on each of them. Assume that nonzero
coefficient norms $|c_i|$ have a common positive lower bound. If
$$
\sum_i c_i\operatorname{tr}\pi_i(1_{g^kK})
$$
is summable for each $0\le k<n$ coprime to $n$, then only finitely many
indices have both $c_i\ne0$ and $\operatorname{tr}\pi_i(1_{gK})\ne0$.
Here the trace uses integration against a fixed Haar measure.

This is an application of `IsKPCyclotomicTrace.finite_of_scalar_pow` to
coset tests. Conjugation gives preservation of the $K$-fixed vectors by
$\pi_i(g)$. Restrict it to that finite-dimensional space to obtain $A_i$.
Powers of the restriction act by the corresponding group powers. Thus
$A_i^n$ acts by the given scalar. The integrated operator of $1_{g^kK}$
has image in the fixed space, since the subgroup indicator maps into it
and left translation composes its action with $\pi_i(g^k)$. On the fixed
space this is $\operatorname{vol}(K)A_i^k$. `character` computes the
trace there. Divide the summable series by the common positive volume
and apply the power trace result.
