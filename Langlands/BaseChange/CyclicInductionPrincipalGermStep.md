# Compact germ comparison at a principal unit

Let \(E/F\) be unramified of degree \(r\). Write \(N=rM\) and
\(\rho:\operatorname{GL}_M(E)\to\operatorname{GL}_N(F)\) for restriction
of scalars in the given coordinates. Take
\(\gamma'=\eta(1+x')\), where \(1+x'\) has unit determinant and \(\eta\)
is a principal unit of \(F\) whose image in \(E\) is a principal unit.
The determinant of \(x'\) has order \(ks\), where \(M=es\) and
\(\gcd(k,e)=1\). Suppose \(\rho(x')\) is regular semisimple.

`CyclicInductionPrincipalGermStepStatement` is the implication in
Waldspurger, *Sur les intégrales orbitales tordues pour les groupes
linéaires*, VIII.1(ii). Given normalized compact germ expansions at
\(\gamma',x'\) and their restrictions, the coefficient identities
\(\Delta(x')g_x(\beta)=g'_x(\beta)\) give
\(\Delta(\gamma')g(\lambda)=g'(\lambda)\) for every slope-zero
partition \(\lambda\). Here \(\Delta\) is the Henniart–Herb transfer
factor and the expansion at each shifted point uses the pushforward
of the quotient measure by the equality of centralizers.

Restriction commutes with the scalar multiplication and with the
matrix shift by \(1\), so \(\rho(\gamma')=\eta(1+\rho(x'))\).
`principalShift_centralizers` gives the equalities of centralizers.
The determinant of a restriction is the norm of the determinant
over \(E\). In the unramified case its order is \(r\) times the order
over \(E\), by `ord_determinant_restrictionEmbeddingAtRank`.
This gives unit determinants for the slope-zero points and order
\(rks\) for the shifted point over \(F\).

`cyclicPrincipalShiftGerms` compares the two expansions through the
order slices of VII.5. The transfer-factor identity in VII.6 supplies
the inverse of the slice scaling power through
`cyclicPrincipalShiftFactor`. Regularity of \(\rho(x')\) and the
eigenunit normalization give \(\Delta(x')\ne 0\), as required to
apply the comparison.
