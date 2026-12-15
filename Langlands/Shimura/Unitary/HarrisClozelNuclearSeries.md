# Summable rank-one expansions

For a bounded operator $A$ on a complex Hilbert space, `NuclearSeries A`
records vectors $x_i,y_i$ such that $\sum_i\|x_i\|\|y_i\|$ is finite and
$Av=\sum_i\langle y_i,v\rangle x_i$ for every $v$. The index type may be
uncountable. The sums use the filter of finite subsets.

## Origin and proof

This is a derived criterion for `Langlands.Analysis.OperatorIdeals.IsTraceClass`.
The forward direction `NuclearSeries.nonempty` uses `leftModulusFactorization`
to write $A=B^2 U$ with $B$ the positive square root of the left modulus
and $U$ a contraction. For the Hilbert basis $b$ witnessing trace class,
take $x_i=Bb_i$ and $y_i=U^*Bb_i$. The product of the two norms is bounded
by $\|Bb_i\|^2$, the real part of the diagonal entry of the left modulus.
Expanding $BUv$ in this basis and applying $B$ gives the vector identity.

Conversely, `NuclearSeries.hasSum` sums the rank-one maps in operator norm
and identifies their sum by evaluation on each vector. Each map has range
of dimension at most one. Thus the rank-weighted sum of norms is bounded
by the given sum, and `traceClassFiniteRankSeries` yields
`NuclearSeries.isTraceClass`.
