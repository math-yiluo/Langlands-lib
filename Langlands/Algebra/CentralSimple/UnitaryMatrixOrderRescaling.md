# Integral rescaling of a matrix normalizing the matrix order

`exists_integral_rescaling` takes a multiplicative valuation \(v\) on
\(L\) and an invertible matrix \(H\) of positive size \(d\).
It assumes \(H^{-1}E_{ij}H\) is entrywise integral for each matrix unit \(E_{ij}\).
The proof chooses an entry \(a=H_{ij}\) of maximal valuation. The matrix
\(X=a^{-1}H\) is integral and \(X_{ij}=1\). Set \(Y=aH^{-1}\).
The \((r,j)\)-entry of \(YE_{si}X\) equals \(Y_{rs}\), so the
conjugation hypothesis makes \(Y\) integral as well.

This is the matrix-normalizer step of the order argument in Kneser,
*Lectures on Galois Cohomology of Classical Groups* (1969), §5.7, printed p. 86 (PDF p. 92).
