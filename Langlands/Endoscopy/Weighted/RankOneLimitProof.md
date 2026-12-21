# The limit of a symmetrically corrected polynomial quotient

`RankOne.rankOneLimit` proves [RankOneLimitStatement](RankOneLimit.md).
The pole order is determined before the radical coordinates are specialized.
This distinction explains why the vector limit holds at every fixed coordinate
while positivity of the limiting norm requires a separate argument.

## Choosing the pole order

`order` uses `Nat.find` to choose the least degree $m$ at which some component
of $P$ has a nonzero coefficient. The given witness has degree at most $N$,
so $m \le N$. With $d=N-m$, all coefficients below $N-d$ vanish and one
coefficient at $N-d$ is nonzero. Conversely, these two properties for any
$d'\le N$ imply $N-d'\le m$ and $m\le N-d'$ respectively. Thus $d'=d$.
The minimum ranges over degrees, so this step needs no finiteness of the
component index set.

## Removing the common power

Write $t=\chi(b)$ and $T=t-1$. For each component $k$, `vectorLimit` uses
`Polynomial.X_pow_dvd_iff` to write $P_k=T^{N-d}Q_k$. By
`Polynomial.coeff_X_pow_mul`, the constant term of $Q_k$ is exactly the
coefficient of $T^{N-d}$ in $P_k$. This factorization also works for a
component that vanishes identically.

Eventually $t\ne 1$ by hypothesis, and $t$ and $u(b)$ are nonzero because
they tend to $1$ and $c\ne 0$. On this set `cancel_parameter` cancels
$T^{N-d}$ from the numerator identity and uses
$t-t^{-1}=T(1+t^{-1})$ to obtain

$$
 (t-t^{-1})^d v(b)_k = \frac{(1+t^{-1})^d}{u(b)} Q_k(T,z).
$$

The scalar tends to $2^d/c$. For fixed $z$, `Polynomial.continuous_eval₂`
gives convergence of the polynomial factor to $Q_k(0,z)$ as $T\to 0$.
Together the component limits give the vector limit
$(2^d/c)\,\mathrm{leading}(P,N,d,z)$, even when the specialization is zero.

## Positivity in the product

Under `PolynomialRatio`, for almost every $x$ choose a component whose
coefficient at $N-d$ is a nonzero polynomial. By
`Langlands.Analysis.ae_eval_ne_zero` its evaluation is nonzero almost
everywhere for the finite product of the given sigma-finite measure that
vanishes on singletons. Quasi-measure preservation of $z_x$ pulls this
conclusion back to almost every $y$. The entire leading vector is then
nonzero. The component may depend on $x$. Only the event for the entire
vector needs joint measurability to apply `Measure.ae_prod_iff_ae_ae`.

`ratioLimit` also pulls the order hypothesis back along the first projection.
At almost every pair we now have this order, nonvanishing of the leading
vector, and the eventual identities for the numerator and the height ratio.
Apply `vectorLimit` there with the data for that pair. Characteristic zero
ensures $2^d/c\ne 0$, including in residue characteristic two. The limiting
norm is therefore strictly positive. Continuity of the norm and
`Filter.Tendsto.rpow_const` give convergence of the ratio to the $s$-th
power of that norm, a positive real number for every $s\in\mathbb R$.
