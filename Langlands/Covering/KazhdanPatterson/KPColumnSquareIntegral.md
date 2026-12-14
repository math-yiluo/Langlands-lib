# Square integrals over separated column fibers

`MirabolicRank.KPColumnSquareIntegralStatement` concerns a smooth representation of a covered mirabolic group with a functional satisfying `HasSquareBound`. Write $u(c)$ for the lifted column shift and $A_g$ for the linear part. Fix a vector $v$, an identity neighborhood $N$ in the general linear group, a product additive Haar measure on columns and $t\ge 0$. The sums
\[
  \sum_i\int |\ell(\rho(u(c))\rho(g_i)v)|^2\,dc
\]
have a common finite bound over all finite families with $|\det A_{g_i}|=t$ and $A_{g_i}^{-1}A_{g_j}\notin N$ for distinct indices.

This is an internal estimate for applying `kpColumnFourierBound`. The proof `kpColumnSquareIntegral` uses `rowMeasure_map_mulVec` and the shift conjugation law to replace $u(c)g_i$ by $g_i u(x)$ at the cost of the factor $t$. A compact open lattice $U$ of shifts fixes $v$, so the resulting integrand is constant on cosets modulo $U$. The quotient is countable by second countability and discreteness. For any finite set of coset representatives, the elements $g_i u(x)$ are separated in the projected mirabolic group. Test the linear part against $N$ to recover the index, then the last column against $U$ to recover the coset. Thus `HasSquareBound` bounds all finite subsums. Summing the integrals over the countable cover by cosets costs at most this bound times the finite measure of $U$.
