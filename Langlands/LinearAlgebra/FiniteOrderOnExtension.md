# A finite-order endomorphism trivial on the ends of an exact sequence

For vector spaces over a field of characteristic zero, consider an exact
sequence \(A\xrightarrow{f}B\xrightarrow{g}C\). If an endomorphism \(a\)
of \(B\) commutes with the identities on \(A\) and \(C\), then
\(d=a-1\) vanishes on the image of \(f\) and takes values in the
kernel of \(g\). Exactness gives \(d^2=0\). By induction,
\(a^n(v)=v+n\,d(v)\) for every \(v\in B\). If \(a^n=1\) for
some positive \(n\), multiplication by \(n\) is injective, so \(d=0\).

`LinearMap.eq_one_of_isOfFinOrder_of_exact` proves this calculation.
It is the elementary extension argument for a finite-order operator
with trivial action on the subspace and quotient in this application
of Laumon (1987), §2.5.1–2.5.3, printed p. 165.

`LinearMap.finrank_eq_add_of_exact` adds dimensions in a short exact sequence.
Rank–nullity for the second map expresses the middle dimension as the sum of
the dimensions of the range and the kernel. Surjectivity identifies the range
with the last space, and exactness and injectivity identify the kernel with the
first space.
