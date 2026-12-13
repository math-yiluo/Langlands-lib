# Descending central multiples of powers

Put $e=2c+1$ and $k=re-1$. The exponent $k$ occurs in the scalar
criterion `cover_mem_center_iff_scalar_power` in `CoverCenter`.
The following calculation uses the condition $a^k\in(F^\times)^n$
directly. It makes no assumption on a choice of cover or section.

For $g\in\mathrm{GL}_r(F)$ define `traceDeterminantScalar` by
$d(g)=\det(g)^e$. If $g=a x^n$, with $a$ acting as a scalar and
$a^k=b^n$, then
$$d(g)=a^{re}d(x)^n=a\,(b d(x))^n.$$
Consequently $d(g)^{-1}g$ is the $n$-th power of $(b d(x))^{-1}x$.
Conversely, if $y^n=d(g)^{-1}g$, taking determinants shows
$\det(y)^{-n}=\det(g)^k$, so $d(g)^k$ is the $n$-th power of
$\det(y)^{-e}$. Both calculations work for any integer $c$.

Suppose $K$ is a number field containing a primitive $n$-th root of unity,
$n>0$, and $g$ is regular elliptic over $K$. Assume that at almost all
finite places $v$ there is a decomposition $g_v=a_v x_v^n$ satisfying
$a_v^k=b_v^n$. Then `exists_central_mul_pow_of_eventually` gives a
rational decomposition with scalar $d(g)$ satisfying the same condition.
Indeed $d$ commutes with base change. The first calculation thus gives local
powers for a single rational matrix $d(g)^{-1}g$, which remains regular
elliptic by `BaseChange.isRegularElliptic_center_mul`. Apply
`exists_gl_pow_of_eventually_gl_pow` from `KPTracePowerDescent` to that
matrix, then use the converse calculation over $K$.
