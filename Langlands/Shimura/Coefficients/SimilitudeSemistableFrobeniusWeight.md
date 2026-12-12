# Frobenius weights with a pair of toric eigenspaces

`SquareZeroPair.HasEigenspaceProjections` requires the idempotents of an
opposite square-zero pair to be the projectors onto two specified eigenspaces
in the given algebra representation. For a semisimple operator this specifies
their action on the whole space.

`AlgebraicRepresentation.isWeilNumber_of_hasEigenvalue_semistableSimilitude`
considers a semisimple similitude of multiplier \(q\) in a faithful complex
linear realization. The two projectors are for the eigenvalues \(q\) and \(1\).
Every other eigenvalue has Weil weight one. If the upper square-zero point at
parameter one acts trivially in the coefficient representation, the
eigenvalues there have the Weil weight of its rational scalar character.

The proof combines the paired idempotent torus identity with the weight
calculation for a similitude whose underlying eigenvalues all have weight one.
For \(r^2=q\), the torus point of parameter \(r^{-1}\) changes the two specified
eigenvalues to \(r\) and preserves the other eigenvalues. The multiplier remains
\(q\). Interpolation on the original eigenvalues expresses the corrected
endomorphism as a polynomial of the original endomorphism. It is semisimple,
and spectral mapping describes all of its eigenvalues. The square identity
gives \(r\) Weil weight one by descent from \(q^2\). Triviality on the upper
square-zero point gives triviality on the correcting torus, so the coefficient
action equals that of the original similitude.
