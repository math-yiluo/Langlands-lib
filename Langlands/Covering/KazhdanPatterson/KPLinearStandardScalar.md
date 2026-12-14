# The standard Satake scalars of the linear spherical model

Let $F$ be a nonarchimedean local field, $\varpi$ a uniformizer, and $\chi$ a central character trivial on integral scalars. Let $E$ be a $p$-adic field with the same residue cardinality $q$ as $F$. For a tuple $z$ of $r+1$ nonzero complex numbers with $\prod_j z_j=\chi(\varpi)$, `kpLinearStandardValue_eq` identifies the linear spherical model value at every standard index $i$ with `standardHeckeScalar E (Eigenvalues.ofTuple z) i`.

This calculation adapts the count in `Langlands.Representation.Unramified.PrincipalSeriesHecke` to the lattice normalization of `KPLinearMinusculeSum`. For a subset $S$ of the coordinates, write $b$ for its indicator. The real number `kpSubsetHalfModulus` is
$$
\prod_{a<b'} \frac{\sqrt{q^{-b_a}}}{\sqrt{q^{-b_{b'}}}}.
$$
`linear_latticeModulus_subset` obtains this product from the diagonal half modulus by evaluating the absolute value of each power of the uniformizer. The lattice character contributes $\prod_{j\in S}z_j$.

For $i\le r$, sum first over the residue labels at each subset of size $i$. The number of labels is $q$ raised to the number of pairs $a<b'$ with $a\in S$ and $b'\notin S$. By `radical_mul_sqrt_modulus` the label count times the half modulus is $(\sqrt q)^{i(r+1-i)}$. The remaining sum is the elementary symmetric coefficient by `elementaryCoefficient_ofTuple`. For $i=r+1$ the only subset is the whole coordinate set, so central compatibility gives the top coefficient directly.
