# The induced character at regular star lifts for tame tuples

For an ordered system of diagonals $d_j$ and characters $\chi_i$,
`kpTupleLeviSum` sums $\prod_i \chi_i(d_{ji})$ weighted by the relative
discriminant at $d_j^m$. This auxiliary sum separates the power in the
geometric weight from the argument of the characters.

`IsKPTameTupleSeries.inducedStar` evaluates the genuine principal series
character at the twisted star lift of $x$ when $x^n$ is regular semisimple.
Assume the defining Hilbert pairing and diagonal cocycle identities and
$\gcd(n,R(1+2c)-1)=1$ in positive rank $R$. Given diagonalizations of $x$
whose powers give a complete system of torus classes for $x^n$, the value is
$n^R$ times the sum at $m=n$ with the transported tuple characters.

The proof applies `kpCoverInducedCharacterFormula` with the given conjugators.
Equivariance of the twisted star map and its diagonal sign formula identify
each lifted conjugate with the torus power section. The finite dimensional
character there is the trace computed by `IsKPTameTupleSeries.torus_trace`.
Factoring out its common degree gives the result, including the empty sum.
