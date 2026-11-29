# The two quadratic base-change cases

For a separable quadratic field extension \(E/F\) in characteristic zero,
`conj` packages its nontrivial automorphism as an algebra involution.
`skew` chooses a nonzero \(\delta=x-c(x)\) for that conjugation \(c\), and
`skewSq` defines \(\Delta=\operatorname{Tr}_{E/F}(\delta^2)/2\) in \(F\).
Its image in \(E\) is \(\delta^2\), since conjugation sends \(\delta\) to
\(-\delta\). Applying conjugation to a linear relation between \(1\) and
\(\delta\) proves their independence. The quadratic degree then gives the
basis `skewBasis`.

For a field \(K\) over \(F\), this basis extends to \(1,\delta_K\) in
\(K\otimes_F E\) with \(\delta_K=1\otimes\delta\). `localConj` fixes \(K\)
and sends \(\delta_K\) to \(-\delta_K\).
`isField_of_not_isSquare` proves that the tensor product is a field when
the image of \(\Delta\) is nonsquare in \(K\). For a nonzero
\(a+b\delta_K\), the product with \(a-b\delta_K\) is \(a^2-\Delta b^2\).
This scalar is nonzero, since its vanishing with \(b\ne 0\) would make
\(\Delta=(a/b)^2\), and with \(b=0\) it would give \(a=0\).

If \(\Delta=r^2\) in \(K\), then \(r\ne 0\).
`splitIdempotent` is \(e=(1+\delta_K/r)/2\). The identity
\(e\delta_K=re\) gives \(e^2=e\) and
\(e(a+b\delta_K)=(a+br)e\). The extended conjugation takes \(e\) to \(1-e\).

These are explicit algebraic forms of the two quadratic cases in
Kneser, *Lectures on Galois Cohomology of Classical Groups* (1969),
§5.7, printed pp. 86–87 (PDF pp. 92–93).
