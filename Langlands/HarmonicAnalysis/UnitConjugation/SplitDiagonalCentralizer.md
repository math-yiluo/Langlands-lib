# Centralizers of distinct-entry diagonals in a split product

In a finite product of matrix algebras over a field \(F\), let \(X\)
be a tuple of diagonal matrices with distinct entries within each factor.
`SplitDiagonalCentralizerStatement` gives three properties of the
centralizer of \(X\). It complements the commutator image, is spanned
by central multiples \(zX^n\) of powers of \(X\), and is isomorphic
as an \(F\)-algebra to the product of the diagonal algebras.

The complement is obtained coordinatewise using `DiagonalAdjoint`.
The intersection of the commutator image and centralizer is zero in
each factor, and rank–nullity gives the sum decomposition. By
interpolation, each centralizer coordinate is a polynomial in its
diagonal matrix. A coefficient supported in one factor and scalar
there is central in the product. Multiplying global powers by these
coefficients and summing over factors gives the asserted span. The
product of the diagonal embeddings gives the algebra isomorphism,
with surjectivity again following from interpolation.

The result describes the regular centralizer in the split
coordinates of the regular-set calculation. The adjoint characteristic
polynomial defines regularity in Harish-Chandra's *Admissible invariant
distributions on reductive \(p\)-adic groups*, Introduction, printed p. 2.
The centralizer slice gives the transverse direction in the conjugation
submersion used in §1.6, Lemma 1.19, printed p. 12.
