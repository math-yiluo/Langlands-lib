# Regular semisimple centralizers in general linear products

`RegularMatrixProductCentralizerStatement` applies to a rational point of
\(\prod_{i\in I}\mathrm{GL}_n \times \mathbb G_m\) over an algebraically closed
field. It uses a ring equivalence from the global sections of the base to the
field to express the matrix coordinates. If each matrix has separable
characteristic polynomial, any representable point centralizer is a split
torus.

The roots of each characteristic polynomial form a list of \(n\) distinct
entries. The diagonal matrix with these entries has the same characteristic
polynomial as the given matrix. The matrix conjugacy theorem in
`Langlands.BaseChange.RegularSemisimpleOrbit` gives a conjugator, and the
inverse ring equivalence lifts the conjugator to matrix coordinates over the
base. The common scalar coordinate of the conjugating point is one.

Postcomposition with a group-scheme isomorphism carries the represented
point centralizer to the represented centralizer of the image point, since
the isomorphism is a group isomorphism on every test scheme. Applying this
to conjugation and using `regularDiagonalProductCentralizer` proves the
claim.
