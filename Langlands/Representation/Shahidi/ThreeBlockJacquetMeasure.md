# The three-block Jacquet change of variables

For three finite block sizes \(a,b,c\), split the \(c\times(a+b)\) matrix in the
exchanged order into \(X\) of size \(c\times b\) and \(Y\) of size \(c\times a\).
Given \(Z\) of size \(b\times a\), `threeBlockJacquetChange` gives \(X\) and
the matrix with \(Y-XZ\) above \(Z\). This is a measurable equivalence.

Splitting the rows and columns decomposes their entrywise measures into
products. After regrouping the three factors the shear is translation in the
\(Y\) coordinate with \(X,Z\) fixed. Translation preserves the additive Haar
measure of that rectangle, which gives exact measure preservation for the
same underlying scalar Haar measure. This is the matrix calculation
for matching the open-cell integrals under induction in stages.

The use of compatible radical measures in factorization is in Shahidi,
*On certain L-functions*, Amer. J. Math. 103 (1981), §2.1, pp. 309–310,
and §3.2, pp. 336–340.
