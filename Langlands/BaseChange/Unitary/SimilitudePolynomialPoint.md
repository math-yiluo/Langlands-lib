# Specializing polynomial points of a torus centralizer

Let $G$ be a group scheme over $k$, $x$ an $F$-point, and $K/F/k$ a tower
of fields. `SimilitudePolynomialRigidity K x` requires that the values under
any two $K$-algebra maps $K[t]\to K$ coincide for every $K[t]$-point of $G$
commuting with the constant extension of $x$.

`similitudePolynomialRigidity_of_torus` derives this property for algebraically
closed $K$ from `IsSimilitudeCentralizerTorus`. The equality of the pointwise
centralizer and the image of the torus on every test algebra applies in
particular to $K[t]$. After base change to $K$ the torus is split by
`IsTorus.isSplitTorus_of_finiteGaloisSplitting`. Each coordinate of the
resulting point is a unit of $K[t]$, hence constant by `Polynomial.isUnit_iff`.
Naturality of the point maps under the splitting, the torus inclusion and
base change transports the equality back to $G$. This uses the same split
coordinates as `SimilitudeCentralizerCoordinates` with specialization maps
in place of Galois automorphisms.
