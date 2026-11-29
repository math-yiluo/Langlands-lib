# Stable lattices and matrix orders

`exists_integral_basisChange` takes a finite family of matrices \(A_i\)
over a field \(L\) and a valuation subring \(O\) that is a principal
ideal ring with fraction field \(L\). If each \(A_i A_j\) is an
\(O\)-linear combination of the family, a single invertible matrix \(P\)
makes all \(P^{-1}A_iP\) entrywise integral. The \(O\)-span of the standard
vectors and their images under all \(A_i\) is a finitely generated full
lattice. The product relations give stability under each \(A_i\).
A basis of the lattice extends to a basis over \(L\) and gives \(P\).

`exists_det_valuation_eq_pow` takes a multiplicative valuation \(v\) on
\(L\) and an invertible matrix \(H\) of positive size \(d\).
If \(H^{-1}E_{ij}H\) is entrywise integral for each matrix unit \(E_{ij}\),
there is a nonzero \(a\in L\) with \(v(\det H)=v(a)^d\).
Choose an entry \(a=H_{ij}\) of maximal valuation. The matrix
\(X=a^{-1}H\) is integral and \(X_{ij}=1\). Set \(Y=aH^{-1}\).
The \((r,j)\)-entry of \(YE_{si}X\) equals \(Y_{rs}\), so the
conjugation hypothesis makes \(Y\) integral as well. By `det_mem`,
both determinants are integral, and \(YX=1\) makes both valuations
equal to one. The formula for \(\det(aX)\) gives the result.

These arguments give the lattice and matrix-normalizer steps of the
order argument in Kneser, *Lectures on Galois Cohomology of Classical
Groups* (1969), §5.7, printed p. 86 (PDF p. 92).
