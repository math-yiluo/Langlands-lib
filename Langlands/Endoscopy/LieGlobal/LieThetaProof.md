# Descent and continuity of the two theta sums

`lieThetaDescent` proves `LieThetaDescentStatement` for the integrands
of Waldspurger, *Le lemme fondamental implique le transfert* (1997),
§§10.8–10.9, pp. 220 and 223.

First apply `chamberMajorant` with all logarithmic parameters zero.
Each nonzero coordinate can serve as its own witness with $A=1$ and
$D=0$. Thus the rational row series has a summable majorant uniform on
each compact subset of the adelic general linear group. The test and
each row substitution are continuous, so the series and the series
of absolute values are continuous on compact neighborhoods. The
adjoint matrix in row coordinates is continuous by continuity of the
algebraic representation, inversion and inverse transpose.
`lieRow_adjoint` identifies the resulting series with the Lie sums.

If $h=ag$ with $a\in G(k)$, naturality of the adjoint action identifies
the term at $X$ for $h$ with the term at $\operatorname{Ad}(a^{-1})X$
for $g$. Rational conjugation is a bijection with inverse given by $a$.
Reindexing therefore identifies the sums for any two representatives.
The quotient topology gives continuity of the descended functions.
The majorant for a singleton matrix proves absolute summability at
each representative, giving both `HasSum` assertions.
