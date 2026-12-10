# Translation comparison for the logarithm of \(\Xi\)

For Iwasawa coordinates with logarithmic \(A\)-projection \(A(g)\), the
quantity `iwasawaLogModulus` is
\[
M(g)=\max_{k\in K}|\rho(A(kg))|.
\]
The maximum exists because \(K\) is compact and the Iwasawa projection is
continuous. Since \(A(k)=0\) on \(K\), joint continuity and compactness give
\(M(g)\to 0\) as \(g\to1\).

For all \(x,g\), `abs_log_sphericalXi_mul_sub_le` bounds
\(|\log\Xi(xg)-\log\Xi(x)|\) by \(M(g)\). Factor \(kx=\exp H\exp Y\,k'\)
in Iwasawa coordinates. Left translation by \(\exp Y\) preserves the
\(A\)-projection and left translation by \(\exp H\) adds \(H\).
Thus the log weights of \(kxg\) and \(kx\) differ by \(\rho(A(k'g))\).
The logarithmic integral comparison then gives the same bound after
integration in \(k\). For groups of inner type, inversion symmetry gives
the bound \(M(g^{-1})\) for \(|\log\Xi(gx)-\log\Xi(x)|\).

The comparison follows from the Iwasawa integral definition of \(\Xi\)
in Wallach, *Real Reductive Groups I* (1988), §3.6.1.
