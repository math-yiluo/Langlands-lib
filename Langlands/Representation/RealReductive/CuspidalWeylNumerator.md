# Characters and signs in the compact Weyl numerator

This module constructs the numerator data in
`IsDiscreteSeriesCharacterFormula` and relates each summand to a
translated Fourier integrand. The determinant convention is the one in
Harish-Chandra (1966), §41, Theorem 16, p. 96 and Knapp (1986), Theorem
12.7, p. 436. The calculations use `CuspidalWeylProducts` with its
positive-exponent factor $D_P$.

For a normalizer representative $n$ write $w$ for its Weyl class. The
transport of a form is precomposition with $\operatorname{Ad}(n)^{-1}$
on the Cartan. The multiplication and kernel identities in
`CompactCartanWeylDifference` show that this transport depends only on
$w$. The half sum for $wQ$ is $w\rho_Q$ by reindexing the sum.
Pull back a character of differential $\lambda-\rho_Q$ by inverse Weyl
conjugation. Changing positive systems from $wQ$ to $Q$ gives analytic
integrality of $w\lambda-\rho_Q$. The proof of `numerator` chooses a
character $\xi_w$ with this differential for each class. It takes
$d_w=(-1)^{|wQ\setminus Q|}$, equal to the adjoint determinant by
`det_adjoint_restrict_eq_neg_one_pow` since the full group is connected.

Suppose $\chi$ has differential $\lambda-\rho_P$. Write $t=\exp X$,
$Y=\operatorname{Ad}(n)^{-1}X$ and $u=\exp Y$. The lemma `term` proves
$$
 D_Q(X)d_w\xi_w(t)=(-1)^{|P\setminus Q|}D_P(Y)\chi(u).
$$
Indeed, the extra exponential taking $\chi(u)$ to $\xi_w(t)$ splits
into shifts from $Q$ to $P$ and from $P$ to $wP$. The second sign equals
$d_w$ by the determinant formula applied to $P$, so the two copies of
$d_w$ cancel. Reindexing identifies $D_{wP}(X)$ with $D_P(Y)$.
