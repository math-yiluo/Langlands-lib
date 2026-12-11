# Scalar extension of an algebraic action at a point

Let \(\rho\) be an algebraic representation over \(R\), let \(R\to S\to T\) be a tower of scalar extensions, and let \(g\) be a similitude over \(S\). `AlgebraicRepresentation.actBaseChangeIntertwiner` identifies the scalar extension to \(T\) of the action of \(g\) with the action of the image of \(g\) over \(T\).

The equivalence is \(T\otimes_S(S\otimes_R W)\simeq T\otimes_R W\). On tensors \(1\otimes y\) the intertwining identity is the naturality equation for \(\rho\) along \(S\to T\). Linearity over \(T\) gives the identity on the whole module.

`AlgebraicRepresentation.hasEigenvalue_actVia_baseChange_iff` uses this equivalence when the point comes by a map of rational algebras from a point of the rational group. The tower map commutes with change of coefficients, so the two equivalent eigenvalue conditions use the original map followed by scalar extension and the composite map, respectively.
