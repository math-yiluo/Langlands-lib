# Testing complex GL standard module exponents by tempered decay

Consider a nonzero map from a complex standard module to an irreducible
admissible block embedded in an irreducible unitary tempered Hilbert
representation of $\mathrm{GL}_n(\mathbb C)$. Let $t_i$ be the real
parts of the position exponents, in weakly decreasing order. For
$n=a+k+1$ with a strict drop at $a$ if $a>0$,
`complex_tempered_tail_nonneg` gives

$$\sum_{j=0}^{k} t_{a+j}\ge 0.$$

This inequality tests the parameters of complex GL factors in the Levi
data of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
[§§1.7 and 2.5](https://arxiv.org/abs/2410.13504). It is derived from
the [complex dominance argument](../../Representation/Archimedean/ComplexDominanceWeak.md)
and the [analytic transfer theorem](ArchimedeanGLAnalytic.md).

Use the compact integral $C(z,v;g)=\int_{U(n)} z(ug)v(u)\,du$ with
$z$ a compact-finite vector in the dual principal series pairing to
zero with the kernel of the map. This pairing is a compact-finite
functional by equivariance. Moving the translate from $z$ to $v$
inverts $g$. The resulting coefficient is
[analytic with the prescribed Lie derivative](../../Representation/Archimedean/ComplexMatrixCoefficientAnalytic.md)
along diagonal subgroups. Thus `complexStandardCoefficient_rate` bounds
any lower exponential rate along the ray with logarithmic direction $d$
by $-2\,\mathrm{diagonalRho}(d)$, using the real multiplicity two of
each root.

Take $d$ to be `tailDirection a (k+1)`, zero on the first $a$ positions
and one on the remaining positions. The annihilator of the kernel
contains a vector $z$ nonzero at the identity. The
[nonvanishing result](../../Representation/Archimedean/ComplexDominanceCut.md)
supplies a standard vector $v$ with nonzero leading integral. At times
$\log(m+1)$ the ray dilates the last $k+1$ coordinates by $m+1$.
By the [coefficient factorization and limit](../../Representation/Archimedean/ComplexDominanceLimit.md),
the norm is a fixed positive constant times $(m+1)$ raised to `tailPower`
times a factor tending to a positive limit. `complex_tail_lower` takes
half this limiting factor as an eventual lower bound. Splitting the
half-sum across the two blocks expresses `tailPower` as
$-2\,\mathrm{diagonalRho}(d)-2\sum_{j=0}^k t_{a+j}$. Comparison proves
the inequality.
