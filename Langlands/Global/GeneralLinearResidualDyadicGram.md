# Strict slope bounds with logarithmic losses

`dyadicGram k p d` is the complex submodule of kernels $G$ satisfying,
for each fixed shift $z$, a bound
$$
  |G(-pt e_k,-pu e_k+z)|\le M_z n^d e^u,
  \qquad n\ge1,\quad 0\le u\le t\le 2^n.
$$
Here $n$ is integral. The condition is stable under translation in the
second variable, so it can be used with the finite height differences of
`exists_gram_of_wallMultiplier`. The loss allows for a power of the logarithm
of the time horizon when estimating integrals close to several poles.

`strict_of_dyadicGram` assumes $G(y,z)=\langle v(y),v(z)\rangle$ and a fixed
vector $w$ pairing with $v(y)$ to give the height character of $s$ for all
$y$. Then $p\Re s_k<1/2$.

## Proof

Suppose the slope is at least $1/2$. At times $t_i=2ni$, $0\le i<2^n$,
divide $v(-pt_i e_k)$ by its pairing with $w$. The magnitude of the
normalizing multiplier is at most $e^{-t_i/2}$. The times are bounded by
$2^{3n}$, so with $A=M_0(3n)^d$ the normalized inner products are bounded
by $A e^{-|t_i-t_j|/2}$, using symmetry of the norm of the inner product.
In particular off the diagonal the bound is at most $A/2^n$.
The squared norm of the sum is at most $2^n\cdot 2A$ by adding the
bounds row by row. Its pairing with $w$ is $2^n$, so Cauchy–Schwarz gives
$1\le 2\|w\|^2 A/2^n$. This contradicts exponential decay against any
fixed polynomial. The argument is a finite-sum refinement of the ray
estimates of `GeneralLinearResidualDatumWallRay`.
