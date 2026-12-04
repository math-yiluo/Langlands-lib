# Central unitarization by a covered determinant twist

For a locally split central extension of a positive-rank general linear group
by roots of unity of order invertible in the field, a smooth scalar character
on the actual centre can be made unitary by a real power of the
residue-normalized determinant absolute value. The twist uses the determinant
of the projection of the cover.

`kpCentralDeterminantOrder` restricts the normalized order of the determinant
of the projection to the actual centre. This order has compact kernel. The image of each
central element is scalar, and a scalar matrix of positive rank has unit
determinant absolute value exactly when its scalar has absolute value one.
The cover projection is proper, so the compact set of norm-one scalars
pulls back to a compact set, whose intersection with the centre is closed.
The order also takes the value \(rn\) at the \(n\)-th power of any lift of a
scalar uniformizer, where \(r\) is the rank and the coefficients are the
\(n\)-th roots of unity. Centrality follows because the commutators of the lift
lie in the central kernel and have exponent dividing \(n\).

Choose the real twist exponent by making the scalar character have norm one
on this central lift. On the compact order kernel the twisted character has
unit norm by smoothness. For any central element, its \(rn\)-th power and the
corresponding power of the chosen lift have the same order. Their ratio
therefore has unit norm, and positivity forces the original twisted value to
have norm one. The resulting `UnitaryCentralCharacter` retains the open kernel
and the scalar action of the twisted representation.

This construction supplies the unitary central-character hypothesis of
the finite-cover square-integrability criterion of Ban and Jantzen,
Theorem 3.4. Kaplan, Lapid and Zou invoke that criterion in the opening of
§7 for the essential square-integrability conclusion of Proposition 7.2,
printed p. 1082.

The central element of determinant order `r * n` is given by `exists_center_kpDeterminantOrder_eq`. Restricting the order homomorphism to the centre and applying `Multiplicative.toAdd` gives its additive order. [Determinant order on the cover](CoverQuasicuspidalUnitarization.md)
