# Conjugation into a regular similitude centralizer

`SimilitudeModel.eventually_conjugate_into_regularCentralizer` shows that every
similitude sufficiently close to a regular semisimple point is conjugate to a
point of its centralizer. Both the conjugating similitude and the centralizer
point can be required to lie in prescribed neighbourhoods of the identity and
the original point, respectively.

The matrix-product slice gives a nearby point of the regular commutant and a
small ambient conjugator \(a\). Write \(\theta\) for the inverse of the
adjoint on units. Since the conjugated matrix is a similitude, conjugation
by \(p=\theta(a)^{-1}a\) sends the slice point to its twist times the
multiplier scalar. Commutativity of the regular commutant implies that the
conjugate of the original matrix by \(p\) still commutes with the original
matrix. As \(p\) is small, the finite characteristic-polynomial fibre forces
it to centralize the original matrix.

The element \(p\) satisfies \(p\theta(p)=1\) in the commutant. The
small-root coboundary lemma gives \(b\) close to one in the same commutant
with \(\theta(b)b^{-1}=p\). The corrected conjugator \(ab\) has multiplier one
and sends the same slice point to the conjugated matrix. This combines the
ambient slice and normalizer result in `RegularMatrixProductSlice` with the
commutant correction used in `SimilitudeLocalConjugacy`.
