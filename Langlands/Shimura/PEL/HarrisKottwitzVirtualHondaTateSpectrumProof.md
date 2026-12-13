# Specializing the twisted matrix

`virtualTwistSpectrum` proves `VirtualTwistSpectrumStatement`. Use a
matrix \(P\) with entries \(T_{ij} X\) over \(\mathbf Q[X]\). For a
rational polynomial \(f\) annihilating the block matrix \((T_{ij} b)\),
each entry of \(f(P)\) vanishes on evaluation at \(b\). The rational
minimal polynomial of \(b\) divides each of those entries. Thus they also
vanish at the chosen complex root \(\alpha\) of that minimal polynomial.
Evaluation commutes with polynomial operations on matrices, so \(f\)
annihilates the complex matrix \(\alpha T\).

The given nonzero row eigenvector of \(T\) has eigenvalue \(\alpha\beta\)
for \(\alpha T\). The auxiliary `row_aeval` proves by polynomial induction
that multiplying this row on the right by \(f(\alpha T)\) scales it by
\(f(\alpha\beta)\). Since the product is zero and the row is nonzero,
that scalar vanishes.
