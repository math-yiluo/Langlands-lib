# The diagonal ratio level and its translates

For $U\le\mathcal O^\times$ open, consider the subgroup
\[
 W=\{(a,b)\in(\mathcal O^\times)^2\mid a/b\in U\}
\]
of the singleton Levi. `leviLevel` defines it by intersecting the compact open product of integral general linear groups with the inverse image of $U$ under the ratio of determinants. In dimension one an invertible matrix is its scalar determinant, and integrality of the matrix and inverse is equivalent to the determinant being a unit. The ratio maps the integral product onto $\mathcal O^\times$, with a lift $x\mapsto (x,1)$.

`Subgroup.inf_relIndex_right` and `Subgroup.relIndex_comap` therefore identify the index of $W$ in the integral product with $d=[\mathcal O^\times:U]$. `leviLevel_volume` applies `Haar.relIndex_mul_measure` to obtain $d\,\mu_M(W)=1$ whenever the integral product has mass one.

Because $U$ consists of units, membership of $(a,b)$ in $W$ is equivalent to $b$ being a unit and $a/b\in U$. It is also equivalent to $a$ being a unit and $b/a\in U$. Thus the two indicators of `constantTerm_eq` for $P=tU$ are the left translates of $1_W$ by $(t,1)$ and $(1,t)$ respectively. `constantTerm_translates` proves the resulting equality of Schwartz–Bruhat functions by evaluation on each diagonal element.
