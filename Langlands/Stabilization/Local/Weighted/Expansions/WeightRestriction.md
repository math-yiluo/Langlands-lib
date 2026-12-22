# Restricting the modified coefficients to a lattice

`WeightRestrictionStatement` isolates the comparison of the vectors and
signed volumes used in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 1, II.3.2(i), p. 280 and the argument after (5), p. 282.
It derives this comparison from the rank-one construction of II.1.4(3),
p. 193, and the definition and projection in II.1.5, pp. 194 and 196 (4).

Let $R$ be a finite set of nonzero vectors in a finite-dimensional real
inner product space, $p$ orthogonal projection to $a$, $J$ a lattice of
characters in $\mathbb Z^I$ and $X$ a $\mathbb Z$-linear map from the
character group to $a$. Keep the roots
$$Q=\{\beta\in R:p\beta\in X(J)\}.$$
Every integral multiple in $R$ of a retained root still belongs to $Q$,
including negative multiples. With the same subgroup $M$ and root subgroups
$U_\beta$ in one ambient group, this gives the same multiple group and
opposite root group for each retained root.

For any given family of rank-one tests for $R$ there exists a family for
$Q$ which works simultaneously for all $u\in M$. The modified vectors
computed using these tests agree at $X\alpha$ for every $\alpha\in J$.
Thus for every basis set $B$ of class $J$ the two values of `basisWeight`
agree. The normalization fixes the Euclidean measure on the span and uses
$$\sqrt{\det(\langle\rho_\alpha,\rho_\gamma\rangle)_{\alpha,\gamma\in B}}
\prod_{\alpha\in B}\operatorname{sgn}\langle X\alpha,\rho_\alpha\rangle,
\qquad \rho_\alpha=\rho(X\alpha).$$
The common factor $2^{-n}$ for counting both root signs in a rank $n$ sum
is external to this weight. The comparison transports the tests. It does
not assert independence of test choices or construct an identification
between root groups of different ambient groups.
