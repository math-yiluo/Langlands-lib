# Compact germ expansions on both sides of restriction

`CyclicInductionGermExistenceStatement` specializes the compact expansion
of Waldspurger (1991), V.11, to the two multiplication charts used in VIII.1.
Let $F\subset E\subset K$ be a tower of $p$-adic fields, with $E/F$
unramified Galois of degree $r$ and a specified cyclic generator.
Suppose multiplication by $z\in K^\times$ over $E$ has rank $m=es>0$,
determinant order $ds$ and regular semisimple restriction to $F$.
Take $e>0$ with $\gcd(e,d)=1$, a continuous character with norm kernel
on $F^\times$, and a scaling unit of order $-d$ in each field. For group
Haar measures giving maximal compact subgroups volume one, bi-invariant
centralizer Haar measures and compatible quotient measures,
`cyclicInductionGermExistence` supplies twisted and ordinary compact germ
expansions indexed by partitions of $s$. Existence holds independently of
any relation between the two centralizer measures.

The proof uses the reindexed tower basis on the base field side. Restriction
multiplies determinant order by $r$, giving $d(rs)$ in rank $e(rs)$.
The determinant criterion gives both compact slope conditions, and regular
semisimplicity descends from the restricted matrix to the original matrix.
The proof normalizes additive Haar measure using the compact open integer
ring and invokes `cyclicCompactGermAtRank` and `cyclicOrdinaryCompactGermAtRank`.

For applications to principal shifts, the norm-order formula shows that
multiplication by an integer unit has determinant of valuation one, while
multiplication by a nonzero element of the maximal ideal has positive
determinant order. Dividing the rank and that positive order by their gcd
gives the reduced denominator and numerator. Surjectivity of the order on
nonzero elements supplies the scaling units.
