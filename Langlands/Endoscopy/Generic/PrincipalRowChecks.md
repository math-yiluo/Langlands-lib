# Principal comparison from finite orbital tests

`PrincipalRowChecksStatement` gives a sufficient condition for the two
matching equations of `PrincipalDescentStatement`. It combines the chart
identities of `PrincipalRowTransferStatement` with the finite test criterion
`RowChecksStatement`. The three Lie spaces $X,Z,Y$ are totally disconnected,
locally compact and Hausdorff. Their acting groups are locally compact and
second countable, act continuously and have two-sided Haar measures.

Let $(A,B)$ and $(B',C)$ be the families of matching equations on $(X,Z)$
and $(Z,Y)$. The two chart hypotheses give, eventually in $n$ for each
fixed test and simultaneously for every index $i$, the twisted transfer sum
$s q_n R_{n,i}(x)$ at $P_n x$ and the ordinary value
$SO_i(\pi M_n y)=q_n D_{n,i}(y)$.

Assume that eventually for every $i$ there are finite lists $j_t,w_u$ of
indices with coefficients $a_t,b_u$. Require `RowChecks` on each difference

$$
 R_{n,i}-\sum_t a_t A_{j_t},\qquad
 \sum_t a_t B_{j_t}-\sum_u b_u B'_{w_u},\qquad
 D_{n,i}-\sum_u b_u C_{w_u}.
$$

The lists can depend on $n,i$, have distinct lengths, repeat terms or be
empty. Each check concerns the value on one separating compact open
indicator per term of the difference. Existence of the separating sets is
included in the hypothesis. The checks use the given orbital measures,
allowing distinct normalizations for repeated orbits.

The conclusion gives one family $U_{n,i}$ of distributions on $Z$. For
each pair $(x,v)$ satisfying the first Lie matching equations, $P_n x$
eventually matches $v$ under the twisted datum with this family. For each
$(v,y)$ satisfying the second equations, eventually for all $i$ one has
$SO_i(\pi M_n(sy))=U_{n,i}(v)$. The statement assumes the chart identities
and the finite checks. It does not assert that Lie matches exist.
