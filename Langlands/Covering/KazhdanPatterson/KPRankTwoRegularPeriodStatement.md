# Comparison of truncated periods with regular power support

`KPRankTwoRegularPeriodStatement` gives the slope and constant term of the
geometric comparison for rank two and twist zero. Use the translated
height windows $J(r)$ determined by the given Iwasawa compact subgroup,
torus restriction and translate. The Haar measure on the determinant
norm-one group is compatible with the ordinary period measure and the
split centralizer measures are fixed on both sides.

The ordinary and covering tests $F,U$ are continuous and compactly
supported on the norm-one group and the quotient by the lifted split
centre respectively. They satisfy `KPRegularOrbitBalance` with some
specified infinite source and finite factors, and $U$ is anti-genuine.
Every ordinary rational class meeting the nonzero locus has regular
semisimple $n$-th power. Every covering class meeting the nonzero locus
is regular semisimple.

Write $c$ for the split degree factor divided by $2n$. Let $p$ be the
sum of the ordinary split orbital integrals over ordered pairs in
`splitPairsOver (ordinaryClasses K F)`. For a sufficiently large finite
selection $S$, write $q_S$ for the corresponding sum weighted at each
infinite place and each place of $S$, then summed over those places. Let
$t_S$ sum the weighted orbital differences, ordinary minus projected,
over `splitPeriodPairs C F U` and the finite places of $S$ alone. Each
weight is the one for the specified translate. As $r$ tends to infinity,

$$
  P_F(J(r))-n P_U(J(r))-2rc(n-1)p
    \longrightarrow -c\big((n-1)q_S+t_S\big),
$$

where $P_F$ is `ordinaryDiagonalPeriod` and $P_U$ is `coveringPeriod`.
The assertion is for every sufficiently large $S$ under inclusion.

The formula comes from `splitPeriod_balance` and `outsideSplit_balance`.
The count of split roots leaves the factor $n-1$, while unweighted
matching removes the slope for paired classes. The infinite-place part
of their weighted difference vanishes by `KPRegularOrbitBalance`.
Regular support excludes the singular corrections, and anti-genuineness
allows the remaining covering classes outside the regular powers to be
handled by `eventually_coveringClassPeriod_zero`.
