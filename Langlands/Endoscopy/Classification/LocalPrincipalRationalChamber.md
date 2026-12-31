# Rational chambers for matrix power tests

`RationalChamberStatement` connects `MatrixChamberStatement` and
`LeviChamberStatement` to the support conditions in
`PacketTable.GLComparison.PrincipalData.RationalRays`. This is an internal
step in the normalized Jacquet comparison of Xu, Appendix A, equation (A.1).

`OrbitModel.extend` takes a local element to its rational model and then
extends scalars to the algebraic closure. `RadicalMatrices` requires
continuous, block diagonal matrix values on these points and a group
homomorphism embedding the radical topologically into the product of the
matrix groups. Its images are block upper unipotent. For one positive
integer \(d\), the \(d\)-th iterate of each twisted adjoint action on the
radical acts in every coordinate by conjugation by the corresponding
matrix value. This allows the matrix value to describe a power of the
twisted element.

Assume a compatible Levi model, these matrix conditions and Galois
descent of the power tests. The scale has norm less than one and the
integral block weights decrease strictly between the specified endpoints.
The power tests then define a geometric chamber. Its rational preimage
is a `Descent.Chamber`, so the radical contracts there and ambient twisted
conjugacy of its points implies twisted conjugacy in the Levi.

For finitely many coordinates there is a further assertion. Let \(S\)
be compact in the local Levi. Suppose translation by \(z_k\) on \(S\)
multiplies each matrix value on the left by the block scalar with
entries \(\pi^{2kw_j}\). If `OnRay` holds eventually for \(z_k S\), it
holds eventually for the rational preimage of the entire power chamber
at scale \(\pi^k\), which is also geometrically a chamber. The compact
support condition supplies strictness and the half modulus identity.
Uniform matrix estimates put the support in the new chamber. The
statement leaves the realization of the models and these compact
support conditions as hypotheses.
