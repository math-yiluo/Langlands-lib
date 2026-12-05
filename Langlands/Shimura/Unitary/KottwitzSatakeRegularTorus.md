# Regular diagonal points in cocharacter cosets

Cartier compares orbital integrals at regular torus elements in *Representations of \(p\)-adic groups*, §4.2 (B), printed pp. 147–148. In geometric coordinates, `IsRegularDiagonalPoint` requires each component matrix to be diagonal with pairwise distinct diagonal entries.

The regular representatives here use an explicit chart construction. In positive matrix size \(n\), multiply a given cocharacter point on the left by the diagonal matrix with entries \((1+p)^{n-1-2k}\) for \(0 \leq k<n\), using the same matrix at every label. The entries lie in \(\mathbf Q_p\), and index reversal sends each entry to its inverse. When \(K\) is unramified at \(p\), geometric descent supplies the multiplying point over the base field and over each unramified coefficient field in the chart. The inverse entries also have norm one, so the multiplying point belongs to the corresponding integral level.

The existence theorems retain the norms of the diagonal entries of the original cocharacter point. If two entries of a perturbed matrix coincide, their norms force the two powers of \(p\) to have the same exponent. Cancelling that power leaves an equality of rational powers with integer exponents of \(1+p\). The injectivity of these powers forces the indices to agree.
