# Determinant of a split action from its corner dimensions

Let $a$ be a unital $k$-algebra action of $\prod_{s\in S} M_n(k)$ on a
finite-dimensional $k$-vector space $X$, where $S$ is finite. Choose an index
$i(s)\in\mathrm{Fin}(n)$ in each factor. Write $E^s_{jl}$ for `splitUnit k s j l`,
the matrix unit in the $s$ factor with all other components zero.

`DetOfFinrankCornerStatement` says that if
$\dim_k\operatorname{im} a(E^s_{i(s)i(s)})=w(s)$ for every $s$, then every
$x$ in the product algebra satisfies
\[
\det_k(a(x))=\prod_{s\in S}\det(x_s)^{w(s)}.
\]
This includes singular matrices and allows zero multiplicities. The field $k$
can be finite.

This is the linear algebra converse to `finrank_corner_of_det` in
`HarrisKottwitzCornerMultiplicity`. The forward direction reads dimensions
from monomial identities over an infinite field. The converse comes from the
matrix unit relations used in `HarrisKottwitzMatrixUnitGenerator`. The units
$E^s_{j i(s)}$ transport each basis vector of the chosen image to a column of
$n$ vectors carrying the standard action of the $s$ factor. Thus the expected
exponents count the standard summands. This module states the converse.
