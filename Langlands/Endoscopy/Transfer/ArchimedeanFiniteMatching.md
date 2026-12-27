# Linear archimedean transfer on finitely many rows

`Langlands.Endoscopy.Transfer.Archimedean.FiniteMatchingStatement`
assumes `CentralAverageStatement` and `StableInterpolationStatement`.
Use `ArchimedeanMatching` with its norm data, source and auxiliary
measures and characters. Assume `CompatibleMeasures` and the two
transformation laws `FactorLaw` for the non-discriminant factor $b$.
In particular, the factor extended by zero obeys the same laws across
the whole domain of regular target elements and arbitrary source points.

Fix a finite set $s$ of strongly ambient-regular rows and an open set
$U\subset H(F)$ containing their projections. The conclusion gives
complex linear maps $L$ from compactly supported smooth source tests and
$A$ from $\mathbb C^s$ into smooth auxiliary tests. For any choices $R$
of source transversals the same maps satisfy
$$
L f = A\big((\text{transferSum}(i,R_i,f))_{i\in s}\big).
$$
Thus $L$ has finite rank, and all its outputs have nonzero locus over
one compact subset of $U$. For any row $j$ geometrically twisted
conjugate to a rational central translate of some $i\in s$, and all
source and stable transversals $R_j,T_j$,
$$
SO(j,T_j,Lf)=\text{transferSum}(j,R_j,f).
$$
Here the raw transfer sum uses the coefficient $b$ times the ratio of
the source and target roots. It vanishes on an empty source locus.

This internal reduction applies finite stable interpolation to the
actual transfer sums. The transformation laws identify the source
loci, and comparison through the projected discriminant identifies the
target roots. Thus the transfer sums obey the required covariance.
Splitting the evaluation map over its image gives the linear choice.
The maps and support bound may depend on $s$. There is no assertion
of simultaneous matching on the remaining rows.
