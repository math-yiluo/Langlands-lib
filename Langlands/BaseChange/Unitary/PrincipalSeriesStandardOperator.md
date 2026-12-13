# The standard intertwining operator

This construction extends the convergent spherical integral of Casselman
(1980, §§2–3, pp. 394–399) to all smooth sections. Write $n$ for a Weyl
representative and $C=U\cap n\overline U n^{-1}$. The standard integral is

$$J_nf(g)=\int_C f(n^{-1}xg)\,dx.$$

A section is bounded on the compact level. Left Borel covariance and Iwasawa
decomposition therefore bound its absolute value everywhere by a constant
times the absolute value of the normalized spherical vector. Local constancy
provides measurability. Convergence of the spherical integral now gives
integrability for every section at every point.

For unipotent covariance use a product decomposition of $U$ with factors
$A=U\cap nUn^{-1}$ and $C$. The limit of compact subgroups hypothesis gives
unimodularity for all three groups. By `measurePreserving_cellAction`,
writing $xu=ax'$ with $a\in A$ gives a measure-preserving change $x\mapsto x'$
for fixed $u\in U$. Left covariance eliminates $n^{-1}an$ from the argument
of the section. For torus covariance change variables by conjugation as in
`PrincipalSeriesIntertwiningCovariance`. The assumed half-modulus identity
cancels the measure factor and yields the translated normalized character.

`standardOperator` packages these integrals as an intertwining map. Each
section's open stabilizer still fixes the output. Linearity uses integrability,
and right translation commutes with the integral. Finally, the normalized
spherical vectors in `SphericalCFunctionStatement` are unique by the fixed-line
calculation. Evaluating at the identity proves that the operator is nonzero on
the spherical vector whenever the c-function is nonzero.
