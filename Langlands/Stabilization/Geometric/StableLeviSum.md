# Place sums in the stable Levi quotient

Arthur, *A stable trace formula III*, §3, pp. 39–40, (3.10)–(3.12′), uses one exceptional local factor in each summand of the global epsilon map. This module derives the stable place sums for the measured Hecke products of [FullStableEpsilon](FullStableEpsilon.md), given the ordinary local maps $b_i$ with compact lifts and exceptional maps $d_v$ with projected lifts. The local domain $J_i$ is a subspace of the Hecke factor. The specified finite set $s$ indexes the exceptional maps.

`auxiliaryClass` is the linear map obtained from `full_auxiliary` on the span of products from the $J_i$. The principal case assumes the ordinary maps kill locally unstable tests. `principalClass` uses `full_principal` on the intersection of that span with the kernel of the measured stable integrals. Here $d_v$ takes only elements of $J_v$ in the local transfer kernel. The regular identities `auxiliary_read` and `principal_read` characterize these maps since `leviRead` is injective.

For a product $f$ from the $J_i$, write $x_v$ for [singleClass](StableLeviSingle.md) with factor $d_v(f_v)$ at $v$ and factors $b_i(f_i)$ elsewhere. Then `auxiliary_sum` gives $\sum_{v\in s} x_v$. For a product with an unstable factor, `principal_sum` gives
$$
\sum_{v\in s,\ f_v\text{ unstable}} x_v.
$$
Both equalities hold in the full Levi quotient. Read regular values, use the corresponding product identity, and use `leviRead_singleClass` for each summand. In the principal identity the kernel condition on the ordinary maps permits the unstable product calculation. The transfer criterion identifies the surviving subtype of $s$, and the sum on its complement is zero.

With the hypotheses of `restrictLevi`, `auxiliary_eval` and `principal_eval` apply a prescribed stable basis distribution $\delta$ after restriction to central height. For each fixed product test, `singleClass_interpolate` on the finite family of terms gives one finite row $a$ of distribution tuples $j$ on the projected block of $\delta$. In the corresponding place sum each $x_v$ contributes
$$
\sum_{j\in\operatorname{supp}a}a_j\,j_v(d_v(f_v))\prod_{i\ne v}j_i(b_i(f_i)).
$$
The interpolation is valid also for singular $\delta$. The row may depend on the test. The result assumes the indicated local maps and makes no identification of the interpolating row with a splitting coefficient.
