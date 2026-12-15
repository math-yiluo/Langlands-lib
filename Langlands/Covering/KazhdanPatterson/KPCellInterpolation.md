# Interpolation of cell projections on finite exponent sets

Fix a finite set $S$ of tuples and a target tuple $z$. The relation
`IsKPCellInterpolation S z a` says that the finitely supported coefficients
$a$ on strict weights satisfy
$$
 \sum_w a(w)\sum_{x\in m}\prod_i x_i^{w_i}
 = \frac{\operatorname{mult}_m(z)}{|\operatorname{Stab}(z)|}
$$
for every multiset $m$ supported in $S$. The inner sum counts repetitions.
The target may lie outside $S$.

`exists_kpCellInterpolation` derives this internal consequence of strict
weight character independence. On the finite-dimensional space of complex
coefficient functions supported on the characters attached to $S$, the
strict evaluations have zero common kernel by
`strictWeightCharacterCoefficients_eq`. Hence they span the dual and a finite
linear combination realizes the scaled coordinate at the character of $z$.
Apply this combination to the character multiplicity function of $m$. The
Jacquet evaluation formula at degree one gives the inner sum, and injectivity
of the tuple-to-character map recovers the count of $z$. The coefficients
do not depend on the multiplicities or on the size of $m$.
