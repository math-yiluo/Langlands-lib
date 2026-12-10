# Special unitary groups over the center

Let \(E/F\) be a separable quadratic field extension and \(B\) a
finite-dimensional central simple \(E\)-algebra. Let \(\tau\) be an
\(F\)-linear involution of \(B\) inducing quadratic conjugation on \(E\).
For a commutative \(E\)-algebra \(R\), write \(q\) for the quotient map
\(R \otimes_F B \to R \otimes_E B\).
`specialUnitaryEquivReducedNormOne` sends a special unitary point \(x\) to
the norm-one unit \(q(x)\).

The split projections in `Langlands.Algebra.CentralSimple.UnitaryRegularSplit`
give an element over \(E\) whose images under \(q\) and \(q \circ \tau_E\) are
\(1\) and \(0\). Its extension to \(R\), together with its complement,
allows arbitrary values of the two projections over \(R\). The source and
target of the combined linear map are finite free \(R\)-modules of equal
rank, so surjectivity gives injectivity. A unitary lift of a unit \(v\) has
the two projections \(v\) and \(v^{-1}\). The first center component of its
relative reduced norm is the reduced norm of \(v\), by
`tensorProj_relativeNorm_eq_reducedNorm`. The involution identity
`relativeReducedNorm_involution` gives the second component as the reduced
norm of \(v^{-1}\). Thus the relative norm is one exactly when the reduced
norm of \(v\) is one.

The projection commutes with change of coefficients by tensor induction.
Applying the resulting natural point comparison to the section algebra of
each test scheme gives `UnitaryAlgebra.centerBaseChangeIso` from the
base-changed special unitary scheme to the scheme `CentralSimpleUnits.normOne E B`.
The latter becomes special linear over a finite Galois splitting field of
\(B\) by `CentralSimpleUnits.Splitting.splittingIso`. The special linear
reductivity theorem and reflection along the two field extensions give
`UnitaryAlgebra.isConnectedReductive_of_secondKind`.
