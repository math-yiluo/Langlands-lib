# Levi induction for the unipotent covering comparison

`CoveringUnipotentStatement` gives the induction in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.4.3–4,
pp. 799–804, and its specialization in VII.8.3, p. 919. It uses
`CoveringLeviRatioStatement` for VII.4.4 (7).

A `Level` uses the geometric coefficients of the rational classes
over the identity parameter in `Input.Parameters`. Each `Pair` has
one level downstairs, one upstairs for each representative $a$ away
from $V$, and linear maps on the invariant test quotients. Its two
real scalars represent $\tau'(G)$ and $\tau'(G^\star)$. The distribution
`push` is

$$
\frac{1}{|A|}\sum_{a\in A}\psi(a)\,\iota_a^* A^\star_a .
$$

Here $A$ indexes the chosen representatives $U_S^V$, while $U$ indexes
$U_V$. A `Chart` identifies the upstairs test spaces at $V$ across
the different outside levels. On a subspace of tests supported in the
chosen neighborhood, the common pullback is the $\chi$-weighted mean
of the translated tests, as in VII.4.3 (1). The chart includes subspaces
for the unipotent distributions, preservation by dual pullback, and
separation downstairs by these tests.

An `Expansion` has common proper Levi indices and Weyl orders on the
two sides, with a strictly smaller rank at every proper Levi. Its
hypotheses are as follows.

* `Expands` gives VI.2.2 (1) downstairs and upstairs with outside level
  $a$ and translated test $u$. A proper weighted integral is linear in
  the Levi distribution. It can depend on the full test downstairs.
* `Traces` gives VII.4.4 (4) for the unipotent traces with the product
  representatives $U\times A$ and weights $\chi(u)\psi(a)$.
* `Compatible` gives the local identity VII.4.4 (6) for the weighted
  integrals of each proper Levi and the character and measure data for
  the comparison of modified Tamagawa ratios.

The first conclusion is the distribution identity at every index,
$$
\tau'(G)^{-1} A_G=\tau'(G^\star)^{-1}\operatorname{push}.
$$
For the second, `Presented` asks for such an expansion with the given
centralizer as one index, at a fixed auxiliary set of places. It uses
the actual outside character values of `DescentAssembly.Family` and
sets the modified simply connected number to one. The conclusion is
`DescentAssembly.Family.Cover.Comparison` at that set and rational lift.
For $M=G_{\eta[d]}$, the formula on p. 919 before VII.8.3 (1) is
$$
 |U[V',d]|^{-1}\sum_{a\in U[V',d]}\omega(a)\,\iota_a^* A_{M_{\rm SC},a}
 = \bigl(\tau(M)\operatorname{covol}(\mathcal A_{M,\mathbb Z})^{-1}\bigr)^{-1}A_M.
$$
Here $A_{M_{\rm SC},a}$ uses the conjugated outside level. The separate
factor $\omega(h[d])$ in the final scalar sum is outside this comparison.

These are conditional assertions. The existence of the expansion for
all sufficiently large sets, the analytic trace formula, the local
weighted comparison and the arithmetic realizations of the scalars
are separate inputs.
