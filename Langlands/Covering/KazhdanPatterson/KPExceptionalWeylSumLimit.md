# The Weyl sum after exceptional normalization

The global intertwining factors in Kazhdan–Patterson,
*Metaplectic forms*, Proposition II.1.2 and §II.1, pp. 112–114,
motivate a scalar calculation for the Borel constant-term expansion.
Suppose the Weyl term \(M_w\) factors as a product of root factors
\(\Lambda_{ij}\) over the positive roots reversed by \(w^{-1}\),
times a regular factor \(H_w\). Normalize by the reciprocal of the
product over all positive roots. At regular parameters with nonzero
root factors, the common factors cancel. This leaves \(H_w\) multiplied
by the product of reciprocal root factors outside the inversion set.

`KPExceptionalWeylSumLimit` assumes the factorization and nonvanishing
eventually on a parameter filter. It also assumes that the factors
\(H_w\) and the reciprocal root factors have limits on this filter,
with zero limits for the simple-root reciprocals. The longest
permutation reverses all positive roots. Any other permutation misses
a simple root, since an inverse permutation that is decreasing at
every adjacent pair is the longest permutation. The missing simple-root
reciprocal makes the limit of that normalized term zero. The finite
sum and its longest term therefore have the same normalized limit,
namely the limit of \(H_{w_0}\).
