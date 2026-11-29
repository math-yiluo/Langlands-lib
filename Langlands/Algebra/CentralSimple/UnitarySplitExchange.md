# Exchange involutions from one factor

For a \(K\)-algebra \(C\) with involution \(t\) and a \(K\)-algebra map
\(p:C\to D\), `splitMap` sends \(x\) to
\((p(x),\operatorname{op}(p(t(x))))\) in \(D\times D^{\mathrm{op}}\).
Reversal of multiplication by \(t\) gives a homomorphism into the
opposite algebra. The involution identity makes `splitMap` intertwine
\(t\) with `swapOp`, which exchanges the two entries using the
opposite-algebra identifications.

`splitMap_bijective` assumes \(p\) is surjective, \(t(e)=1-e\), and \(p(e)=1\),
with \(C\) and \(D\) finite-dimensional over \(K\) and
\(\dim_K C=2\dim_K D\). For a pair with entries lifted to \(y,z\in C\),
the element \(ey+(1-e)t(z)\) has the required images under \(p\) and
\(p\circ t\). The resulting surjection is bijective by the dimension equality.

`exists_exchange_equiv` composes two such product equivalences through
the common product. It intertwines the two involutions and identifies
specified elements whenever their images under both coordinate maps agree.

This is the product-algebra argument behind the split case of Kneser,
*Lectures on Galois Cohomology of Classical Groups* (1969), §5.7,
printed p. 86 (PDF p. 92).
