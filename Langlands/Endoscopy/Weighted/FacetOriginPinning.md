# A pinning adapted to chart vectors

The simple vectors in a pinning on a subsystem can be chosen to agree
with the vectors inherited from a larger chart. This module makes that
choice over a field and describes the matrices in the resulting pinned
comparison.

## Choosing the pinning

`LeviCoordinates.RootVectors` records nonzero vectors on every root line,
with labels in a set \(R\) of ambient roots. For each root, the Levi
coordinate identity rewrites the ambient weight as the root of the actual
group. The root space has dimension one by
`SplitKillingForm.finrank_weightSpace_root`. Scalar multiplication by the
chosen nonzero vector is therefore a linear equivalence from the field
onto that space. `RootVectors.pin` installs these equivalences on the
simple roots of any specified base, keeping the same group, torus and
root datum. `coords` retains the original Levi coordinates and
`rootVector` identifies the new simple vectors by evaluation at one.

## Reading the matrices

For a split pinning \(p\) and a Chevalley model \(M\) of its based root
datum, `Facet.pinnedLieMatrix` applies the differential of the inverse
pinned isomorphism and then `M.lieMat`. Both maps are injective.
On a simple root vector, [`lieMat_rootVector`](FacetWordIntegrality.md)
gives the corresponding Chevalley matrix.
Functoriality of conjugation gives the adjoint formula with `modelMatrix`,
and the Lie algebra identification for the general linear group carries
the bracket to the matrix commutator.

The differential of a Chevalley root parametrization sends the standard
epsilon vector to a vector whose matrix is the first divided power
\(e_j^{(1)}\). In the calculation the pinned isomorphism cancels with
its inverse, leaving `M.rootLie`. For a simple root this gives the
prescribed pinned matrix by `lieMat_rootVector`. For an arbitrary root,
torus equivariance places the differential in the root space. The root
parametrization is a monomorphism, so its differential on the epsilon
vector is nonzero. The dimension-one result now gives the nonzero scalar
multiple in `pinnedLieMatrix_root`.

The pinned torus square reduces the calculation on any coefficient
algebra to `affinePointsEquiv_torusToGL`. Transport of characters by
`chevalleyIso_charOf` identifies the diagonal entries with evaluations
of the weights. Applying the formula over the dual numbers and taking
epsilon coefficients gives `pinnedLieMatrix_toral`. For a tangent with
Levi coordinates \(Y\), the entry at \(a\) is
\(Y(L^{-1}(\mathrm{wt}(a)))\). This extends the toral matrix calculation
of `FacetOrbitDepthModel` to pinnings over a general field.
