# Corollary II.2.4 on the rank-two root line

For the trace-zero twist of an exceptional inducing character of the rank-two
cover, Corollary II.2.4 of Kazhdan and Patterson (*Metaplectic forms*,
pp. 121–122) has one positive root. The completed factor on the right of the
factorization is \(\pi^{r_2}\Lambda(1+n z)\), where \(r_2\) is the number of
complex places. The limit in the corollary divides the finite coefficient by
the finite root \(L\)-function at \(n z\) and multiplies it by the product of
the coordinate Jacquet integrals at the base character.

`KPFiniteWhittakerContinuationProperties.exists_rankTwo_line` applies
`exists_kpRankTwoFiniteWhittakerLine` to these identities. The entire Jacquet
functional evaluates on each open-cell family by its coordinate integral.
On the dominant half-plane the continued Eisenstein series is the convergent
series of the flat family, whose Whittaker coefficient at the identity
depends only on the root parameter. The resulting limit retains the
corollary's constant, which is chosen before the finite section.
